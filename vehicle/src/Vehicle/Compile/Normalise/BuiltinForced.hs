module Vehicle.Compile.Normalise.BuiltinForced where

import Control.Applicative ((<|>))
import Data.Maybe (isJust)
import Data.Ratio
import Vehicle.Compile.Normalise.Quote (Quote (..))
import Vehicle.Compile.Prelude
import Vehicle.Data.Builtin.Core.BasicOperations (ComparisonOp, comparisonOp)
import Vehicle.Data.Builtin.Interface
import Vehicle.Data.Builtin.Interface.Blocked
import Vehicle.Data.Builtin.Interface.Print (PrintableBuiltin)
import Vehicle.Data.Code.ForcedValue
import Vehicle.Data.Code.Interface
import Vehicle.Data.Real (ExtendedRational (..))
import Vehicle.Data.Tensor
import Vehicle.Data.Variable.Bound.Context.Name

-- Okay so the important thing to remember about this module is that we have
-- a variety of different typing schemes for builtins (standard, polarity,
-- linearity etc.). Normalisation needs to work for all of these, and
-- therefore we can't guarantee what the implicit and instance arguments are
-- going to be for a given builtin. However, explicit arguments are always
-- the same in every type system.

-- Therefore this can be viewed as a type of runtime irrelevance, where only
-- the explicit arguments are runtime relevant. This notion isn't made
-- explicit in the code below. Maybe there's a nice way of doing so?

-----------------------------------------------------------------------------
-- Main method

type MonadNormBuiltin m = MonadLogger m

type BlockingArgs expr builtin = [expr builtin]

data BuiltinEvaluationResult expr thunk builtin
  = -- The builtin was evaluated and has returned a term that
    -- can undergo no further evaluation.
    FullyEvaluated (expr builtin)
  | -- The builtin was evaluated and returned a term that
    -- can undergo further evaluation.
    PartiallyEvaluated (thunk builtin)
  | -- The builtin could not be evaluated.
    Unevaluable (BlockingArgs expr builtin)

-- | A method for evaluating an application.
-- Although there is only one implementation of this type, it needs to be
-- passed around as an argument to avoid dependency cycles between
-- this module and the module in which the general NBE algorithm lives in.
type EvalApp expr thunk builtin m =
  NamedBoundCtx ->
  thunk builtin ->
  [GenericArg (thunk builtin)] ->
  m (expr builtin)

type Eval expr builtin m =
  NamedBoundCtx ->
  BoundEnv builtin ->
  Expr builtin ->
  m (expr builtin)

data EvalScheme expr thunk builtin m
  = forall args.
    (IsArgs args) =>
    StandardEvaluation (args (thunk builtin) -> m (BuiltinEvaluationResult expr thunk builtin))
  | Derived Identifier
  | None

-- | A type-class for builtins that can be normalised compositionally.
class (PrintableBuiltin builtin) => NormalisableBuiltin builtin where
  evalScheme ::
    ( MonadLogger m,
      Quote (expr builtin) (Expr builtin),
      NormalisableExpr expr thunk builtin m,
      HasBuiltinConstructor expr thunk,
      HasLambdaConstructor expr thunk Closure
    ) =>
    builtin ->
    EvalScheme expr thunk builtin m
  blockingStatus :: builtin -> ForcedSpine builtin -> BlockingStatus builtin
  isTypeClassOp :: builtin -> Bool
  isCast :: (MonadLogger m) => Provenance -> builtin -> Maybe ([GenericArg (Expr builtin)] -> m (Expr builtin))

class (Monad m) => NormalisableExpr expr thunk builtin m where
  force :: thunk builtin -> m (expr builtin)

instance (Monad m) => NormalisableExpr ForcedValue ForcedValue builtin m where
  force = return

instance (Monad m) => NormalisableExpr Expr Expr builtin m where
  force = return

type TensorOpEvalData expr thunk args builtin =
  ( Accessor (expr builtin) (args (thunk builtin)),
    expr builtin -- The element type
  )

class HasLiftableTensorOperations expr thunk builtin where
  liftableTensorOp1s :: [TensorOpEvalData expr thunk TensorOp1Args builtin]
  liftableTensorOp2s :: [TensorOpEvalData expr thunk TensorOp2Args builtin]

data TensorLiteralAccessor expr builtin
  = forall a. (Eq a) => Wrapper (Accessor (expr builtin) (Tensor a))

class HasTensorLiterals expr builtin where
  tensorLiterals :: [TensorLiteralAccessor expr builtin]

{-
tryTensorLiterals ::
  HasTensorLiterals expr builtin =>
  (Accessor (expr builtin) (Tensor a) -> Maybe b) ->
  expr builtin ->
  Maybe b
tryTensorLiterals f = go tensorLiterals
  where
    go :: [TensorLiteralAccessor expr builtin] -> Maybe a
    go = \case
      Wrapper accessor : prims ->
        case f accessor of
          Just xss -> Just $ mkExpr $ stack elemDims xss
          Nothing -> Nothing
      [] -> Nothing
-}

--------------------------------------------------------------------------------
-- Evaluation

type EvalSimple expr thunk args builtin m =
  ( HasBuiltinConstructor expr thunk,
    NormalisableExpr expr thunk builtin m
  ) =>
  args (thunk builtin) ->
  m (BuiltinEvaluationResult expr thunk builtin)

type EvalSimplePartial expr thunk args builtin m =
  args (thunk builtin) ->
  Maybe (m (expr builtin))

evalTensorOp1 ::
  forall expr thunk builtin a m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasTensorExpr expr thunk builtin, Eq a) =>
  Accessor (expr builtin) (TensorOp1Args (thunk builtin)) ->
  Accessor (expr builtin) (Tensor a) ->
  (a -> a) ->
  EvalSimple expr thunk TensorOp1Args builtin m
evalTensorOp1 accessOp accessLit op (TensorOp1Args vds vxs) = do
  ds' <- force vds
  xs' <- force vxs
  case (ds', xs') of
    (_ds, getExpr accessLit -> Just t) ->
      return $ FullyEvaluated $ mkExpr accessLit $ mapTensor op t
    (IDimCons _ ds, getExpr accessConstTensor -> Just xs) ->
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessConstTensor $ mapConstTensorValue (evalFull ds) xs
    (IDimCons _ ds, getExpr accessStackTensor -> Just xs) ->
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessStackTensor $ mapStackTensorElements (evalFull ds) xs
    _ -> return $ Unevaluable [ds', xs']
  where
    evalFull :: thunk builtin -> thunk builtin -> thunk builtin
    evalFull ds x = exprToArg $ mkExpr accessOp (TensorOp1Args ds x)

evalTensorOp2 ::
  forall expr thunk builtin a m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasTensorExpr expr thunk builtin, Eq a) =>
  Accessor (expr builtin) (TensorOp2Args (thunk builtin)) ->
  Accessor (expr builtin) (Tensor a) ->
  (a -> a -> a) ->
  Maybe a ->
  Maybe a ->
  Maybe a ->
  Maybe a ->
  EvalSimple expr thunk TensorOp2Args builtin m
evalTensorOp2 accessOp2 accessLit =
  evalHeteroTensorOp2 accessOp2 accessLit accessLit

evalHeteroTensorOp2 ::
  forall expr thunk builtin a b m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasTensorExpr expr thunk builtin, Eq a, Eq b) =>
  Accessor (expr builtin) (TensorOp2Args (thunk builtin)) ->
  Accessor (expr builtin) (Tensor a) ->
  Accessor (expr builtin) (Tensor b) ->
  (a -> a -> b) ->
  Maybe a ->
  Maybe a ->
  Maybe a ->
  Maybe a ->
  EvalSimple expr thunk TensorOp2Args builtin m
evalHeteroTensorOp2 accessOp2 inputLit outputLit op leftUnit rightUnit leftZero rightZero (TensorOp2Args vds vxs vys) = do
  fds <- force @expr vds
  fxs <- force @expr vxs
  fys <- force @expr vys
  case (fds, fxs, fys) of
    (_ds, getExpr inputLit -> Just xs, getExpr inputLit -> Just ys) -> do
      return $ FullyEvaluated $ mkExpr outputLit $ zipWithTensor op xs ys
    (IDimCons _ ds, getExpr accessConstTensor -> Just xs, getExpr accessConstTensor -> Just ys) -> do
      let newConstValue = evalFull ds (constValue xs) (constValue ys)
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessConstTensor $ xs {constValue = newConstValue}
    -- Unlike const tensors, we need to eval stack tensors as after being combined with constants, short-circuiting of
    -- operations may allow for further reduction.
    (IDimCons _ ds, getExpr inputLit -> Just xs, getExpr accessStackTensor -> Just ys) -> do
      let newElements = zipWith (evalFull ds) (unstackExpr xs) (stackElements ys)
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessStackTensor $ ys {stackElements = newElements}
    (IDimCons _ ds, getExpr accessStackTensor -> Just xs, getExpr inputLit -> Just ys) -> do
      let newElements = zipWith (evalFull ds) (stackElements xs) (unstackExpr ys)
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessStackTensor $ xs {stackElements = newElements}
    (IDimCons _ ds, getExpr accessStackTensor -> Just xs, getExpr accessStackTensor -> Just ys) -> do
      let newElements = zipWith (evalFull ds) (stackElements xs) (stackElements ys)
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessStackTensor $ xs {stackElements = newElements}
    _ -> do
      maybeLeftConst <- getConstValue fxs
      maybeRightConst <- getConstValue fys
      if isJust leftUnit && leftUnit == maybeLeftConst
        then return $ PartiallyEvaluated $ exprToArg fys
        else
          if isJust rightUnit && rightUnit == maybeRightConst
            then return $ PartiallyEvaluated $ exprToArg fxs
            else
              if isJust leftZero && leftZero == maybeLeftConst
                then return $ PartiallyEvaluated $ exprToArg fxs
                else
                  if isJust rightZero && rightZero == maybeRightConst
                    then return $ PartiallyEvaluated $ exprToArg fys
                    else return $ Unevaluable [fds, fxs, fys]
  where
    evalFull :: thunk builtin -> thunk builtin -> thunk builtin -> thunk builtin
    evalFull d x y = exprToArg $ mkExpr accessOp2 $ TensorOp2Args d x y

    unstackExpr :: Tensor a -> [thunk builtin]
    unstackExpr xs = exprToArg . mkExpr inputLit <$> unstack xs

    getConstValue :: expr builtin -> m (Maybe a)
    getConstValue = \case
      (getExpr inputLit -> Just (ConstantTensor _ v)) -> return $ Just v
      (getExpr accessConstTensor -> Just constTensor) -> do
        forcedValue <- force $ constValue constTensor
        getConstValue forcedValue
      _ -> return Nothing

evalReduceTensor ::
  forall expr thunk builtin a m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasTensorExpr expr thunk builtin, PrintableBuiltin builtin) =>
  Accessor (expr builtin) (TensorReductionArgs (thunk builtin)) ->
  Accessor (expr builtin) (Tensor a) ->
  Accessor (expr builtin) (TensorOp2Args (thunk builtin)) ->
  (a -> a -> a) ->
  a ->
  EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceTensor accessReductionOp accessLit accessOp2 op2 unit (TensorReductionArgs vds vxs) = do
  fds <- force @expr vds
  fxs <- force @expr vxs
  return $ case (fds, fxs) of
    (_, getExpr accessLit -> Just xs) ->
      FullyEvaluated $ mkExpr accessLit $ foldTensor op2 unit xs
    (IDimCons _ ds, getExpr accessStackTensor -> Just xs) ->
      PartiallyEvaluated $ exprToArg $ foldl (foldFn ds) (mkExpr accessLit (ZeroDimTensor unit)) (stackElements xs)
    (IDimNil, _) ->
      PartiallyEvaluated $ exprToArg fxs
    _ ->
      Unevaluable [fds, fxs]
  where
    evalFull :: thunk builtin -> thunk builtin -> expr builtin
    evalFull ds xs = mkExpr accessReductionOp (TensorReductionArgs ds xs)

    evalBop :: thunk builtin -> thunk builtin -> thunk builtin -> expr builtin
    evalBop ds xs ys = mkExpr accessOp2 (TensorOp2Args ds xs ys)

    foldFn :: thunk builtin -> expr builtin -> thunk builtin -> expr builtin
    foldFn ds r y = evalBop ds (exprToArg r) (exprToArg $ evalFull ds y)

-----------------------------------------------------------------------------
-- Individual builtin evaluation
-----------------------------------------------------------------------------
-- Not

evalNot ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin) =>
  EvalSimple expr thunk TensorOp1Args builtin m
evalNot = evalTensorOp1 accessNotTensor accessBoolTensorLiteral not

-----------------------------------------------------------------------------
-- And

evalAnd ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin) =>
  EvalSimple expr thunk TensorOp2Args builtin m
evalAnd = evalTensorOp2 accessAndTensor accessBoolTensorLiteral (&&) (Just True) (Just True) (Just False) (Just False)

-----------------------------------------------------------------------------
-- Or

evalOr ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin) =>
  EvalSimple expr thunk TensorOp2Args builtin m
evalOr = evalTensorOp2 accessOrTensor accessBoolTensorLiteral (||) (Just False) (Just False) (Just True) (Just True)

-----------------------------------------------------------------------------
-- Implies

evalImplies ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin) =>
  EvalSimple expr thunk TensorOp2Args builtin m
evalImplies (TensorOp2Args ds xs ys) = do
  let notXs = exprToArg $ mkExpr accessNotTensor (TensorOp1Args ds xs)
  let notXsOrYs = exprToArg $ mkExpr accessOrTensor (TensorOp2Args ds notXs ys)
  return $ PartiallyEvaluated notXsOrYs

-----------------------------------------------------------------------------
-- ReduceAnd

evalReduceAndTensor ::
  forall m expr thunk builtin.
  (MonadNormBuiltin m, Quote (expr builtin) (Expr builtin), HasLambdaConstructor expr thunk Closure, HasBuiltinConstructor expr thunk, NormalisableBuiltin builtin, BuiltinHasNatType builtin, BuiltinHasIndexLiterals builtin, BuiltinHasForeach builtin, BuiltinHasTensors builtin, BuiltinHasListLiterals builtin, BuiltinHasNatLiterals builtin, BuiltinHasBoolLiterals builtin, HasTensorLiterals expr builtin, HasLiftableTensorOperations expr thunk builtin) =>
  EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceAndTensor (TensorReductionArgs dims tensor) = do
  forcedTensor <- force @expr tensor
  case getExpr accessAndTensor forcedTensor of
    Just (TensorOp2Args ds xs ys) -> do
      let xs' = exprToArg $ mkExpr accessReduceAnd (TensorReductionArgs dims xs)
      let ys' = exprToArg $ mkExpr accessReduceAnd (TensorReductionArgs dims ys)
      return $ PartiallyEvaluated $ exprToArg $ mkExpr accessAndTensor (TensorOp2Args ds xs' ys')
    _ -> unoptimisedEvalReduceAndTensor (TensorReductionArgs dims (exprToArg forcedTensor))

unoptimisedEvalReduceAndTensor ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin, PrintableBuiltin builtin) =>
  EvalSimple expr thunk TensorReductionArgs builtin m
unoptimisedEvalReduceAndTensor =
  evalReduceTensor accessReduceAnd accessBoolTensorLiteral accessAndTensor (&&) True

-----------------------------------------------------------------------------
-- ReduceOr

evalReduceOrTensor :: (MonadNormBuiltin m, HasBoolExpr expr thunk builtin, PrintableBuiltin builtin) => EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceOrTensor = evalReduceTensor accessReduceOr accessBoolTensorLiteral accessOrTensor (||) False

-----------------------------------------------------------------------------
-- If

evalIf :: forall m expr thunk builtin. (MonadNormBuiltin m, HasBoolExpr expr thunk builtin) => EvalSimple expr thunk IfArgs builtin m
evalIf (IfArgs _t c e1 e2) = do
  fc <- force @expr c
  case fc of
    IBoolLiteral True -> return $ PartiallyEvaluated e1
    IBoolLiteral False -> return $ PartiallyEvaluated e2
    _ -> return $ Unevaluable [fc]

-----------------------------------------------------------------------------
-- Index

evalCompareIndex ::
  forall m expr thunk builtin.
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin, BuiltinHasIndexLiterals builtin) =>
  ComparisonOp ->
  EvalSimple expr thunk IndexComparisonArgs builtin m
evalCompareIndex op (IndexComparisonArgs _ _ v1 v2) = do
  v1' <- force @expr v1
  v2' <- force @expr v2
  case (v1', v2') of
    (IIndexLiteral x _, IIndexLiteral y _) ->
      return $ FullyEvaluated $ IBoolLiteral (comparisonOp op x y)
    _ -> return $ Unevaluable [v1', v2']

-----------------------------------------------------------------------------
-- Nat

evalNatOp2 ::
  forall m expr thunk builtin.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasNatExpr expr thunk builtin) =>
  (Int -> Int -> Int) ->
  EvalSimple expr thunk Op2Args builtin m
evalNatOp2 f (Op2Args vx vy) = do
  fx <- force @expr @thunk vx
  fy <- force @expr @thunk vy
  case (fx, fy) of
    (INatLiteral x, INatLiteral y) -> return $ FullyEvaluated $ INatLiteral (f x y)
    _ -> return $ Unevaluable [fx, fy]

evalAddNat ::
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasNatExpr expr thunk builtin) =>
  EvalSimple expr thunk Op2Args builtin m
evalAddNat = evalNatOp2 (+)

evalMulNat ::
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasNatExpr expr thunk builtin) =>
  EvalSimple expr thunk Op2Args builtin m
evalMulNat = evalNatOp2 (*)

evalCompareNat ::
  forall m expr thunk builtin.
  (MonadNormBuiltin m, HasBuiltinConstructor expr thunk, NormalisableExpr expr thunk builtin m, HasBoolExpr expr thunk builtin, HasNatExpr expr thunk builtin) =>
  ComparisonOp ->
  EvalSimple expr thunk Op2Args builtin m
evalCompareNat op (Op2Args vx vy) = do
  fx <- force @expr vx
  fy <- force @expr vy
  case (fx, fy) of
    (INatLiteral x, INatLiteral y) -> return $ FullyEvaluated $ IBoolLiteral (comparisonOp op x y)
    _ -> return $ Unevaluable [fx, fy]

-----------------------------------------------------------------------------
-- List

evalMapList ::
  forall expr thunk builtin m.
  (MonadLogger m, HasBuiltinConstructor expr thunk, NormalisableExpr expr thunk builtin m, BuiltinHasListLiterals builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  Eval expr builtin m ->
  MapListArgs (thunk builtin) ->
  m (expr builtin)
evalMapList ctx evalApp eval (MapListArgs a b f xs) = evalList xs
  where
    evalList :: thunk builtin -> m (expr builtin)
    evalList vxs = do
      fxs <- force vxs
      case fxs of
        INil _ -> return $ INil b
        ICons _ v vs -> do
          v' <- exprToArg <$> evalApp ctx f [explicit v]
          vs' <- exprToArg <$> evalMapList ctx evalApp eval (recArgs vs)
          return $ ICons b v' vs'
        vs -> return $ mkExpr accessMapList (recArgs $ exprToArg vs)

    recArgs :: thunk builtin -> MapListArgs (thunk builtin)
    recArgs = MapListArgs a b f

evalFoldList ::
  forall m expr thunk builtin.
  (MonadLogger m, HasBuiltinConstructor expr thunk, NormalisableExpr expr thunk builtin m, BuiltinHasListLiterals builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  Eval expr builtin m ->
  FoldListArgs (thunk builtin) ->
  m (expr builtin)
evalFoldList ctx evalApp eval (FoldListArgs a b f e xs) = evalList xs
  where
    evalList :: thunk builtin -> m (expr builtin)
    evalList vxs = do
      fxs <- force vxs
      case fxs of
        INil _ -> force e
        ICons _ v vs -> do
          r <- exprToArg <$> evalFoldList ctx evalApp eval (recArgs vs)
          evalApp ctx f [explicit v, explicit r]
        vs -> return $ mkExpr accessFoldList (recArgs $ exprToArg vs)

    recArgs :: thunk builtin -> FoldListArgs (thunk builtin)
    recArgs = FoldListArgs a b f e

-----------------------------------------------------------------------------
-- Rational tensors

evalNegRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp1Args builtin m
evalNegRatTensor = evalTensorOp1 accessNegRatTensor accessRatTensorLiteral (\x -> -x)

evalLogRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp1Args builtin m
evalLogRatTensor _x = return $ Unevaluable []

evalExpRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp1Args builtin m
evalExpRatTensor _x = return $ Unevaluable []

evalAddRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalAddRatTensor = evalTensorOp2 accessAddRatTensor accessRatTensorLiteral (+) (Just 0) (Just 0) Nothing Nothing

evalMulRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalMulRatTensor = evalTensorOp2 accessMulRatTensor accessRatTensorLiteral (*) (Just 1) (Just 1) (Just 0) (Just 0)

evalSubRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalSubRatTensor = evalTensorOp2 accessSubRatTensor accessRatTensorLiteral (-) Nothing (Just 0) Nothing Nothing

evalDivRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalDivRatTensor = evalTensorOp2 accessDivRatTensor accessRatTensorLiteral (/) Nothing (Just 1) Nothing Nothing

evalMinRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalMinRatTensor = evalTensorOp2 accessMinRatTensor accessRatTensorLiteral min Nothing Nothing Nothing Nothing

evalMaxRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalMaxRatTensor = evalTensorOp2 accessMaxRatTensor accessRatTensorLiteral max Nothing Nothing Nothing Nothing

evalPowRatTensor :: forall expr thunk builtin m. (MonadNormBuiltin m, HasRatExpr expr thunk builtin) => EvalSimple expr thunk TensorOp2Args builtin m
evalPowRatTensor (TensorOp2Args _ xs e) = do
  xs' <- force @expr xs
  e' <- force @expr e
  case (xs', e') of
    (IRatTensor t, IRatLiteral (Finite n))
      -- We can only evaluate this if the exponent is an integer
      | denominator n == 1 -> return $ FullyEvaluated $ IRatTensor (mapTensor (^^ numerator n) t)
    _ -> return $ Unevaluable [xs', e']

evalReduceAddRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin, PrintableBuiltin builtin) => EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceAddRatTensor = evalReduceTensor accessReduceAddRat accessRatTensorLiteral accessAddRatTensor (+) 0

evalReduceMulRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin, PrintableBuiltin builtin) => EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceMulRatTensor = evalReduceTensor accessReduceMulRat accessRatTensorLiteral accessMulRatTensor (*) 1

evalReduceMinRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin, PrintableBuiltin builtin) => EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceMinRatTensor = evalReduceTensor accessReduceMinRat accessRatTensorLiteral accessMinRatTensor min PosInfinity

evalReduceMaxRatTensor :: (MonadNormBuiltin m, HasRatExpr expr thunk builtin, PrintableBuiltin builtin) => EvalSimple expr thunk TensorReductionArgs builtin m
evalReduceMaxRatTensor = evalReduceTensor accessReduceMaxRat accessRatTensorLiteral accessMaxRatTensor max NegInfinity

evalCompareRatTensorPointwise ::
  (MonadNormBuiltin m, HasBoolExpr expr thunk builtin, HasRatExpr expr thunk builtin, PrintableBuiltin builtin) =>
  ComparisonOp ->
  EvalSimple expr thunk TensorOp2Args builtin m
evalCompareRatTensorPointwise op =
  evalHeteroTensorOp2
    (applyAccessor accessCompareRatTensorPointwise op)
    accessRatTensorLiteral
    accessBoolTensorLiteral
    (comparisonOp op)
    Nothing
    Nothing
    Nothing
    Nothing

-----------------------------------------------------------------------------
-- Generic vector operations

evalAtVector ::
  forall expr thunk builtin m.
  (MonadNormBuiltin m, BuiltinHasIndexLiterals builtin, HasVectorExpr expr thunk builtin) =>
  EvalSimple expr thunk AtVectorArgs builtin m
evalAtVector (AtVectorArgs _t _d vector index) = do
  vector' <- force @expr vector
  index' <- force @expr index
  case (vector', index') of
    (IVecLiteral _t _d xs, IIndexLiteral i _) -> do
      return $ PartiallyEvaluated (xs !! i)
    _ -> return $ Unevaluable [vector', index']

-----------------------------------------------------------------------------
-- Generic tensor operations
-----------------------------------------------------------------------------

-----------------------------------------------------------------------------
-- At

unoptimisedEvalAtTensor ::
  forall expr thunk builtin m.
  (MonadNormBuiltin m, HasTensorLiterals expr builtin, BuiltinHasListLiterals builtin, BuiltinHasIndexLiterals builtin, HasTensorExpr expr thunk builtin) =>
  EvalSimple expr thunk AtTensorArgs builtin m
unoptimisedEvalAtTensor (AtTensorArgs _t _d ds tensor index) = do
  fIndex <- force @expr index
  fTensor <- force @expr tensor
  let maybeResult = case fIndex of
        IIndexLiteral i _ -> do
          goLiterals fTensor i tensorLiterals
            <|> case fTensor of
              (getExpr accessStackTensor -> Just stackArgs) -> Just $ return $ PartiallyEvaluated $ stackElements stackArgs !! i
              (getExpr accessConstTensor -> Just constArgs) -> Just $ return $ PartiallyEvaluated $ exprToArg $ mkExpr accessConstTensor $ constArgs {constDims = ds}
              _ -> Nothing
        _ -> Nothing
  case maybeResult of
    Nothing -> return $ Unevaluable [fIndex, fTensor]
    Just result -> result
  where
    goLiterals :: expr builtin -> Int -> [TensorLiteralAccessor expr builtin] -> Maybe (m (BuiltinEvaluationResult expr thunk builtin))
    goLiterals fTensor i literals = case literals of
      Wrapper Access {..} : remainingLiterals -> case getExpr fTensor of
        Just xs -> Just $ return $ FullyEvaluated $ mkExpr (xs `at` i)
        Nothing -> do
          goLiterals fTensor i remainingLiterals
      _ -> Nothing

type HasOptimisedAtBuiltins builtin =
  ( NormalisableBuiltin builtin,
    BuiltinHasListLiterals builtin,
    BuiltinHasNatType builtin,
    BuiltinHasNatLiterals builtin,
    BuiltinHasIndexLiterals builtin,
    BuiltinHasTensors builtin,
    BuiltinHasForeach builtin
  )

-- | An optimised evaluation procedure for `Foreach` that attempts to minimise the
-- amount of work needed by lifting operations to higher-tensor levels.
-- For example `foreach i . xs ! i + ys ! i` becomes `xs + ys`.
evalForeachTensor ::
  forall expr thunk builtin m.
  (MonadNormBuiltin m, Quote (expr builtin) (Expr builtin), HasBuiltinConstructor expr thunk, NormalisableExpr expr thunk builtin m, HasTensorLiterals expr builtin, HasLiftableTensorOperations expr thunk builtin, HasLambdaConstructor expr thunk Closure, HasOptimisedAtBuiltins builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  Eval expr builtin m ->
  ForeachTensorArgs (thunk builtin) ->
  m (expr builtin)
evalForeachTensor ctx evalApp eval (ForeachTensorArgs typ d ds fn) =
  case getExpr accessForcedLamC fn of
    Just (binder, Closure env body) -> do
      let lv = boundCtxLv ctx
      let newEnv = extendEnvWithBound lv binder env
      let newCtx = nameOf binder : ctx
      body' <- eval newCtx newEnv body
      let createForeach t newBody = do
            forcedBody <- force newBody
            let newBody' = quote @(expr builtin) mempty (lv + 1) forcedBody
            let newLam = mkExpr accessForcedLamC (binder, Closure (namedBoundContextToEnv ctx) newBody')
            let args = ForeachTensorArgs t d ds newLam
            unoptimisedEvalForeachTensor ctx evalApp args
      result <- liftForeach newCtx createForeach lv d typ (exprToArg body')
      return result
    _ -> unexpectedExprError "NBE" "foreachIndex"

liftForeach ::
  forall expr thunk builtin m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk builtin m, HasTensorLiterals expr builtin, HasBuiltinConstructor expr thunk, HasLiftableTensorOperations expr thunk builtin, HasOptimisedAtBuiltins builtin, HasLambdaConstructor expr thunk Closure) =>
  NamedBoundCtx ->
  (thunk builtin -> thunk builtin -> m (expr builtin)) ->
  Lv ->
  thunk builtin ->
  thunk builtin ->
  thunk builtin ->
  m (expr builtin)
liftForeach ctx evalForeach lv d typeValue bodyValue = do
  forcedDim <- force d
  go forcedDim typeValue bodyValue
  where
    go :: expr builtin -> thunk builtin -> thunk builtin -> m (expr builtin)
    go dim typ body = do
      showFusionEntry ctx body
      forcedBody <- force body
      let maybeResult =
            goOp1 dim forcedBody liftableTensorOp1s
              <|> goOp2 dim forcedBody liftableTensorOp2s
              <|> goConst forcedBody
              <|> goLiterals dim forcedBody tensorLiterals
      result <- case maybeResult of
        Just result -> result
        Nothing -> do
          maybeAtResult <- goAt forcedBody
          case maybeAtResult of
            Just result -> return result
            Nothing -> evalForeach typ body
      showFusionExit ctx result

    -- Distribute the `forallIndex` across a liftable operation (e.g. `not`).
    -- e.g. `foreach i . op (x(i))` -> `op (foreach i . x(i))`
    goOp1 :: expr builtin -> expr builtin -> [TensorOpEvalData expr thunk TensorOp1Args builtin] -> Maybe (m (expr builtin))
    goOp1 dim body = \case
      (accessOp1, typ) : remainingOp1s -> case getExpr accessOp1 body of
        Just (TensorOp1Args ds e) -> Just $ do
          e' <- exprToArg <$> go dim (exprToArg typ) e
          return $ mkExpr accessOp1 (TensorOp1Args (exprToArg $ IDimCons d ds) e')
        _ -> goOp1 dim body remainingOp1s
      [] -> Nothing

    -- Distribute the `forallIndex` across a liftable operation (e.g. `and`).
    -- e.g. `foreach i . x(i) op y(i)` -> `(foreach i . x(i)) op (forall i . y(i))`
    goOp2 :: expr builtin -> expr builtin -> [TensorOpEvalData expr thunk TensorOp2Args builtin] -> Maybe (m (expr builtin))
    goOp2 dim body = \case
      (accessOp2, typ) : remainingOps -> case getExpr accessOp2 body of
        Just (TensorOp2Args ds e1 e2) -> Just $ do
          e1' <- exprToArg <$> go dim (exprToArg typ) e1
          e2' <- exprToArg <$> go dim (exprToArg typ) e2
          let newSpine = TensorOp2Args (exprToArg $ IDimCons d ds) e1' e2'
          return $ mkExpr accessOp2 newSpine
        _ -> goOp2 dim body remainingOps
      [] -> Nothing

    -- Eliminate `forall i . xs ! i` into `xs`
    goAt :: expr builtin -> m (Maybe (expr builtin))
    goAt value = case getExpr accessAtTensor value of
      Just (AtTensorArgs _ _ _ xs i) -> do
        i' <- force i
        case getExpr accessBoundVarC i' of
          Just (lv1, [] :: [GenericArg (thunk builtin)]) | lv1 == lv -> Just <$> force xs
          _ -> return Nothing
      _ -> return Nothing

    goLiterals :: expr builtin -> expr builtin -> [TensorLiteralAccessor expr builtin] -> Maybe (m (expr builtin))
    goLiterals dim value literals = case literals of
      Wrapper Access {..} : remainingLiterals -> case (getExpr value, dim) of
        (Just xs, INatLiteral dim') -> Just $ return $ mkExpr $ extendTensor dim' xs
        _ -> goLiterals dim value remainingLiterals
      _ -> Nothing

    goConst :: expr builtin -> Maybe (m (expr builtin))
    goConst value = case getExpr accessConstTensor value of
      Just (ConstTensorArgs t x ds) ->
        Just $
          return $
            mkExpr accessConstTensor $
              ConstTensorArgs t x (exprToArg $ IDimCons d ds)
      _ -> Nothing

unoptimisedEvalForeachTensor ::
  forall m expr thunk builtin.
  (MonadLogger m, NormalisableExpr expr thunk builtin m, HasTensorLiterals expr builtin, HasTensorExpr expr thunk builtin, BuiltinHasNatLiterals builtin, BuiltinHasIndexLiterals builtin, BuiltinHasForeach builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  ForeachTensorArgs (thunk builtin) ->
  m (expr builtin)
unoptimisedEvalForeachTensor ctx evalApp args@(ForeachTensorArgs t d ds f) = do
  d' <- force @expr d
  case d' of
    INatLiteral n -> do
      xs <- traverse (\i -> exprToArg <$> evalApp ctx f [explicit (exprToArg $ IIndexLiteral i d)]) [0 .. (n - 1 :: Int)]
      return $ mkExpr accessStackTensor (StackTensorArgs t d ds xs)
    _ -> return $ mkExpr accessForeachTensor args

-----------------------------------------------------------------------------
-- Stack

evalStackTensor ::
  (MonadNormBuiltin m, HasTensorLiterals expr builtin, BuiltinHasNatLiterals builtin, HasTensorExpr expr thunk builtin) =>
  EvalSimple expr thunk StackTensorArgs builtin m
evalStackTensor = evalStackTensorWithPrimitives tensorLiterals

evalStackTensorWithPrimitives ::
  forall m expr thunk builtin.
  (MonadNormBuiltin m, BuiltinHasNatLiterals builtin, HasTensorExpr expr thunk builtin) =>
  [TensorLiteralAccessor expr builtin] ->
  EvalSimple expr thunk StackTensorArgs builtin m
evalStackTensorWithPrimitives tensorLits (StackTensorArgs _t d ds xs) = do
  fd <- force @expr d
  fds <- getDims ds
  -- If we know that all the tensors being stacked are concrete tensors, then
  -- we must know the dimensions as well.
  maybeResult <- case (fd, fds) of
    (INatLiteral n, Just ns) | length xs == n -> do
      fxs <- traverse force xs
      sequence $ go ns fxs tensorLits
    _ -> return Nothing
  case maybeResult of
    Nothing -> return $ Unevaluable [fd]
    Just result -> return result
  where
    go :: TensorShape -> [expr builtin] -> [TensorLiteralAccessor expr builtin] -> Maybe (m (BuiltinEvaluationResult expr thunk builtin))
    go elemDims elements = \case
      Wrapper Access {..} : prims ->
        case traverse getExpr elements of
          Just xss -> Just $ return $ FullyEvaluated $ mkExpr $ stack elemDims xss
          Nothing -> go elemDims elements prims
      [] -> Nothing

-----------------------------------------------------------------------------
-- Const

evalConstTensor ::
  forall expr thunk builtin m.
  ( MonadNormBuiltin m,
    NormalisableExpr expr thunk builtin m,
    HasTensorLiterals expr builtin,
    BuiltinHasNatLiterals builtin,
    HasTensorExpr expr thunk builtin
  ) =>
  EvalSimple expr thunk ConstTensorArgs builtin m
evalConstTensor (ConstTensorArgs _t xs ds) = do
  fxs <- force xs
  -- Pattern matching on ds here is technically a bug as blocking will not
  -- function correctly. However, to fix it we would need to go via `StackTensor`
  -- and in particular make `StackTensor` take the size argument as an expression.
  -- Our type-system can't handle that easily yet.
  maybeDims <- getDims ds
  case (\dims -> go dims fxs tensorLiterals) =<< maybeDims of
    Just result -> return $ FullyEvaluated result
    _ -> do
      forcedDims <- force ds
      return $ Unevaluable [fxs, forcedDims]
  where
    go :: [Int] -> expr builtin -> [TensorLiteralAccessor expr builtin] -> Maybe (expr builtin)
    go dims fxs = \case
      [] -> Nothing
      Wrapper Access {..} : prims -> case getExpr fxs of
        Just t -> case t of
          ZeroDimTensor v -> Just $ mkExpr $ ConstantTensor dims v
          _ -> developerError "Non-zero dimensional tensor argument for ConstTensor"
        Nothing -> go dims fxs prims

evalForeachVector ::
  forall m expr thunk builtin.
  (MonadLogger m, NormalisableExpr expr thunk builtin m, HasTensorLiterals expr builtin, HasVectorExpr expr thunk builtin, BuiltinHasNatLiterals builtin, BuiltinHasIndexLiterals builtin, BuiltinHasForeach builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  Eval expr builtin m ->
  ForeachVectorArgs (thunk builtin) ->
  m (expr builtin)
evalForeachVector ctx evalApp _eval args@(ForeachVectorArgs t d f) = do
  d' <- force @expr d
  case d' of
    INatLiteral n -> do
      xs <- traverse (\i -> exprToArg <$> evalApp ctx f [explicit (exprToArg $ IIndexLiteral i d)]) [0 .. (n - 1 :: Int)]
      return $ IVecLiteral t d xs
    _ -> return $ mkExpr accessForeachVector args

evalIterate ::
  forall m expr thunk builtin.
  (MonadLogger m, NormalisableExpr expr thunk builtin m, HasNatExpr expr thunk builtin, BuiltinHasIterate builtin) =>
  NamedBoundCtx ->
  EvalApp expr thunk builtin m ->
  Eval expr builtin m ->
  IterateArgs (thunk builtin) ->
  m (expr builtin)
evalIterate ctx evalApp _eval args@(IterateArgs t f n e) = do
  n' <- force @expr n
  case n' of
    INatLiteral 0 -> force e
    INatLiteral v -> do
      let recFn = exprToArg $ mkBuiltin accessIterateBuiltin () [t, explicit f, explicit (exprToArg $ INatLiteral (v - 1))]
      evalApp ctx f [explicit recFn, explicit e]
    _ -> return $ mkExpr accessIterate args

-----------------------------------------------------------------------------
-- Utils

getDim ::
  forall expr thunk builtin m.
  (NormalisableExpr expr thunk builtin m, HasNatExpr expr thunk builtin, Monad m) =>
  thunk builtin ->
  m (Maybe Int)
getDim value = do
  forcedValue <- force @expr value
  return $ case forcedValue of
    INatLiteral n -> Just n
    _ -> Nothing

getDimsExprs ::
  forall expr thunk builtin m.
  (NormalisableExpr expr thunk builtin m, HasNatType expr thunk builtin, HasNatExpr expr thunk builtin, HasListExpr expr thunk builtin, Monad m) =>
  thunk builtin ->
  m (Either (expr builtin) [thunk builtin])
getDimsExprs value = do
  forcedValue <- force @expr value
  case forcedValue of
    IDimNil -> return $ Right []
    IDimCons d ds -> do
      r <- getDimsExprs ds
      return ((d :) <$> r)
    e -> return $ Left e

getDims ::
  (NormalisableExpr expr thunk builtin m, HasNatType expr thunk builtin, HasNatExpr expr thunk builtin, HasListExpr expr thunk builtin, Monad m) =>
  thunk builtin ->
  m (Maybe TensorShape)
getDims value = do
  dims <- getDimsExprs value
  case dims of
    Left {} -> return Nothing
    Right xs -> do
      rs <- traverse getDim xs
      return $ sequence rs

-----------------------------------------------------------------------------
-- Logging

showFusionEntry :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> expr builtin -> m ()
showFusionEntry _ctx _expr = return ()

showFusionExit :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> expr builtin -> m (expr builtin)
showFusionExit _ctx = return

{-
showFusionEntry :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> Value builtin -> m ()
showFusionEntry ctx expr = do
  logDebug MidDetail $ "fusion-entry" <+> prettyFriendly (WithContext expr ctx)
  -- logDebug MidDetail $ "nbe-entry" <+> prettyFriendly (WithContext expr (boundEnvToCtx boundEnv)) <+> "   { boundEnv =" <+> prettyFriendly boundEnv <+> "}"
  -- logDebug MidDetail $ "nbe-entry" <+> prettyVerbose expr -- <+> "   { boundEnv=" <+> prettyVerbose boundEnv <+> "}"
  incrCallDepth
  return ()

showFusionExit :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> Value builtin -> m (Value builtin)
showFusionExit ctx result = do
  decrCallDepth
  -- logDebug MidDetail $ "nbe-exit" <+> prettyVerbose result
  logDebug MidDetail $ "fusion-exit" <+> prettyFriendly (WithContext result ctx)
  return result
-}

fusionEnter ::
  (MonadLogger m, PrintableBuiltin builtin) =>
  NamedBoundCtx ->
  expr builtin ->
  m ()
fusionEnter _ctx _value = return ()

fusionExit ::
  (MonadLogger m, PrintableBuiltin builtin) =>
  NamedBoundCtx ->
  Maybe (thunk builtin, expr builtin) ->
  m (Maybe (thunk builtin, expr builtin))
fusionExit _ctx result = return result

{-
fusionEnter :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> Value builtin -> m ()
fusionEnter ctx value = do
  logDebug MaxDetail $ "fusion-enter" <+> prettyFriendly (WithContext value ctx)
  incrCallDepth

fusionExit :: (MonadLogger m, PrintableBuiltin builtin) => NamedBoundCtx -> Maybe (VArg builtin, Value builtin) -> m (Maybe (VArg builtin, Value builtin))
fusionExit ctx result = do
  decrCallDepth
  logDebug MaxDetail $
    "fusion-exit" <+> case result of
      Nothing -> ""
      Just (dims, value) -> prettyFriendly (WithContext value ctx) <+> parens (prettyFriendly (WithContext (argExpr dims) ctx))
  return result-}

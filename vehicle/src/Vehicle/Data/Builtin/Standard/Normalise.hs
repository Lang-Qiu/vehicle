{-# OPTIONS_GHC -Wno-orphans #-}

module Vehicle.Data.Builtin.Standard.Normalise
  ( foldReduceAndComparison,
  )
where

import Vehicle.Data.Builtin.Core as Syntax
import Vehicle.Data.Builtin.Interface
import Vehicle.Data.Builtin.Interface.Blocked
import Vehicle.Data.Builtin.Interface.Normalise
import Vehicle.Data.Builtin.Standard.Core
import Vehicle.Data.Code.Interface
import Vehicle.Data.Code.Value
import Vehicle.Data.Real (ExtendedRational (..))
import Vehicle.Prelude (HasIdentifier (identifierOf))

---------------------------------------------------------------------------------
--- Normalisation

instance (HasBuiltinConstructor expr thunk) => HasTensorLiterals expr Builtin where
  tensorLiterals =
    [ Wrapper accessBoolTensorLiteral,
      Wrapper accessNatTensorLiteral,
      Wrapper accessRatTensorLiteral
    ]

instance (HasBuiltinConstructor expr thunk, NormalisableExpr expr thunk) => HasLiftableTensorOperations expr thunk Builtin where
  liftableTensorOp1s =
    [ (getExpr accessNegRatTensor, evalNegRatTensor, IRatType),
      (getExpr accessNotTensor, evalNot, IBoolType)
    ]

  liftableTensorOp2s =
    [ (getExpr accessAddRatTensor, evalAddRatTensor, IRatType),
      (getExpr accessMulRatTensor, evalMulRatTensor, IRatType),
      (getExpr accessSubRatTensor, evalSubRatTensor, IRatType),
      (getExpr accessDivRatTensor, evalDivRatTensor, IRatType),
      (getExpr accessMinRatTensor, evalMinRatTensor, IRatType),
      (getExpr accessMaxRatTensor, evalMaxRatTensor, IRatType),
      (getExpr accessAndTensor, evalAnd, IBoolType),
      (getExpr accessOrTensor, evalOr, IBoolType),
      compPointwise Eq,
      compPointwise Ne,
      compPointwise Le,
      compPointwise Lt,
      compPointwise Ge,
      compPointwise Gt
    ]
    where
      compPointwise op = (getExpr (accessArgsForOp accessCompareRatTensorPointwise op), evalCompareRatTensorPointwise op, IBoolType)

instance NormalisableBuiltin Builtin where
  evalScheme = \case
    BuiltinFunction f -> case f of
      CompareIndex op -> Simple (evalCompareIndex op)
      CompareNat op -> Simple (evalCompareNat op)
      CompareRatTensorPointwise op -> Simple (evalCompareRatTensorPointwise op)
      Not -> Simple evalNot
      And -> Simple evalAnd
      Or -> Simple evalOr
      Add AddNat -> Simple evalAddNat
      Mul MulNat -> Simple evalMulNat
      Neg NegRatTensor -> Simple evalNegRatTensor
      Add AddRatTensor -> Simple evalAddRatTensor
      Sub SubRatTensor -> Simple evalSubRatTensor
      Mul MulRatTensor -> Simple evalMulRatTensor
      Div DivRatTensor -> Simple evalDivRatTensor
      Min MinRatTensor -> Simple evalMinRatTensor
      Max MaxRatTensor -> Simple evalMaxRatTensor
      Pow PowRatTensor -> Simple evalPowRatTensor
      Log LogRatTensor -> None
      Exp ExpRatTensor -> None
      ReduceAddRatTensor -> Simple evalReduceAddRatTensor
      ReduceMulRatTensor -> Simple evalReduceMulRatTensor
      ReduceMinRatTensor -> Simple evalReduceMinRatTensor
      ReduceMaxRatTensor -> Simple evalReduceMaxRatTensor
      ReduceAndTensor -> NonSimple evalReduceAndTensor
      ReduceOrTensor -> Simple evalReduceOrTensor
      If -> Simple evalIf
      Implies -> Simple evalImplies
      AtVector -> Simple evalAtVector
      AtTensor -> NonSimple evalAtTensor
      StackTensor -> Simple evalStackTensor
      ConstTensor -> Simple evalConstTensor
      FoldList -> NonSimple evalFoldList
      MapList -> NonSimple evalMapList
      ForeachTensor -> NonSimple evalForeachTensor
      ForeachVector -> NonSimple evalForeachVector
      Iterate -> NonSimple evalIterate
      QuantifyRatTensor {} -> None
      QuantifyRecord {} -> None
    BuiltinCast c -> case c of
      FromNat FromNatToNat -> Simple evalFromNatToNat
      FromNat FromNatToIndex -> Simple evalFromNatToIndex
      FromNat FromNatToRat -> Simple evalFromNatToRat
      FromRat FromRatToRat -> Simple evalFromRatToRat
      FromVectorToList -> Simple evalVectorToList
    DerivedFunction f -> Derived (identifierOf f)
    _ -> None

  blockingStatus = \case
    BuiltinFunction f -> functionBlockingStatus f
    BuiltinCast c -> castBlockingStatus c
    DerivedFunction f -> derivedFunctionBlockingStatus f
    _ -> return DoesNotReduce

  isTypeClassOp = \case
    TypeClassOp {} -> True
    _ -> False

  isCast p b = case b of
    BuiltinCast c -> Just $ case c of
      FromNat FromNatToNat -> forceEvalSimpleBuiltin p b evalFromNatToNat
      FromNat FromNatToIndex -> forceEvalSimpleBuiltin p b evalFromNatToIndex
      FromNat FromNatToRat -> forceEvalSimpleBuiltin p b evalFromNatToRat
      FromRat FromRatToRat -> forceEvalSimpleBuiltin p b evalFromRatToRat
      FromVectorToList -> forceEvalSimpleBuiltin p b evalVectorToList
    BuiltinFunction StackTensor ->
      Just $
        -- Also force stacks to resolve as they are kind of cast.
        forceEvalSimpleBuiltin p b evalStackTensor
    _ -> Nothing

evalFromNatToNat ::
  (MonadNormBuiltin m, NormalisableExpr expr thunk) =>
  EvalSimple expr thunk FromNatToSimpleArgs Builtin m
evalFromNatToNat (FromNatToSimpleArgs v _) = return $ force v

evalFromNatToIndex ::
  forall m expr thunk.
  (MonadNormBuiltin m, NormalisableExpr expr thunk, HasBuiltinConstructor expr thunk) =>
  EvalSimple expr thunk FromNatToIndexArgs Builtin m
evalFromNatToIndex args@(FromNatToIndexArgs d value _) = do
  let forcedValue = force @expr value
  return $ case forcedValue of
    INatLiteral v -> IIndexLiteral v d
    _ -> mkExpr accessFromNatToIndex args

evalFromNatToRat ::
  forall m expr thunk.
  (MonadNormBuiltin m, NormalisableExpr expr thunk, HasBuiltinConstructor expr thunk) =>
  EvalSimple expr thunk FromNatToSimpleArgs Builtin m
evalFromNatToRat args@(FromNatToSimpleArgs value _) = do
  let forcedValue = force @expr value
  return $ case forcedValue of
    INatLiteral n -> IRatLiteral $ Finite $ fromIntegral n
    _ -> mkExpr accessFromNatToRat args

evalFromRatToRat ::
  (MonadNormBuiltin m, NormalisableExpr expr thunk) =>
  EvalSimple expr thunk Op1Args Builtin m
evalFromRatToRat (Op1Args x) = return $ force x

evalVectorToList ::
  forall expr thunk m.
  (MonadNormBuiltin m, NormalisableExpr expr thunk, HasBuiltinConstructor expr thunk) =>
  EvalSimple expr thunk VectorToListArgs Builtin m
evalVectorToList args@(VectorToListArgs t d xs) = do
  let d' = force @expr d
  return $ case d' of
    INatLiteral n | n == length xs -> mkListExpr t xs
    _ -> mkExpr accessFromVectorToList args

foldReduceAndComparison ::
  TensorReductionArgs (Value Builtin) ->
  Maybe (Value Builtin)
foldReduceAndComparison (TensorReductionArgs _ tensor) =
  case getExpr accessCompareRatTensorPointwise tensor of
    (Just (op, TensorOp2Args (IDimCons d ds) xs ys)) | op /= Ne -> do
      let compareArgs = TensorReduceComparisonArgs d ds xs ys
      Just $ mkExpr accessCompareRatTensorReduced (op, compareArgs)
    _ -> Nothing

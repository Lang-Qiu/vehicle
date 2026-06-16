{-# OPTIONS_GHC -Wno-orphans #-}

module Vehicle.Compile.Normalise.NBEForced where

{-
  ( MonadNorm,
    normalise,
    normaliseInEmptyFreeEnv,
    normaliseAppInEmptyFreeEnv,
    normaliseInFreeCtx,
    normaliseApp,
    evalBuiltin,
    evalRecordAcc,
    normaliseClosure,
    normaliseClosureInCtx,
    eval,
    evalInEmptyEnv,
    evalApp,
    findInstanceArg,
    lookupIdentValue,
  )
where

import Data.Data (Proxy (..))
import Data.List.NonEmpty as NonEmpty (toList)
import Data.Map.Ordered.Strict qualified as OMap
import GHC.Stack (HasCallStack)
import Vehicle.Compile.Prelude
import Vehicle.Compile.Print
import Vehicle.Data.Builtin.Interface (Accessor (..))
import Vehicle.Compile.Normalise.BuiltinForced
import Vehicle.Data.Builtin.Interface.Print
import Vehicle.Data.Code.Interface (IsArgs (..))
import Vehicle.Data.Code.ForcedValue
import Vehicle.Data.Variable.Bound.Context.Generic
import Vehicle.Data.Variable.Bound.Context.Name.Class (MonadReadableNameContext (getNameContext))
import Vehicle.Data.Variable.Bound.Context.Name.Core
import Vehicle.Data.Variable.Free.Context.Class (MonadFreeContext (..))
import Vehicle.Data.Variable.Free.Context.Instance (runFreeContextT, runFreshFreeContextT)

-- NOTE: there is no evaluatation to NF in this file. To do it
-- efficiently you should just evaluate to WHNF and then recursively
-- evaluate as required.

-----------------------------------------------------------------------------
-- Specialised methods for when the normalised builtins is the same as the
-- unnormalised builtins and has the standard set of datatypes.

normalise ::
  forall builtin m.
  (MonadNorm builtin m, MonadBoundContext (Type builtin) m, MonadFreeContext builtin m) =>
  Expr builtin ->
  m (ForcedValue builtin)
normalise e = do
  boundCtx <- getBoundCtx (Proxy @(Type builtin))
  let boundEnv = boundContextToEnv boundCtx
  eval (toNamedBoundCtx boundCtx) boundEnv e

normaliseInFreeCtx ::
  (MonadNorm builtin m) =>
  FreeCtx builtin ->
  NamedBoundCtx ->
  BoundEnv builtin ->
  Expr builtin ->
  m (ForcedValue builtin)
normaliseInFreeCtx freeCtx ctx boundEnv expr = do
  runFreeContextT freeCtx $ eval ctx boundEnv expr

normaliseInEmptyFreeEnv ::
  forall builtin m.
  (MonadNorm builtin m) =>
  NamedBoundCtx ->
  BoundEnv builtin ->
  Expr builtin ->
  m (ForcedValue builtin)
normaliseInEmptyFreeEnv ctx env expr =
  runFreshFreeContextT (Proxy @builtin) $ eval ctx env expr

normaliseApp ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  ForcedValue builtin ->
  ForcedSpine builtin ->
  m (ForcedValue builtin)
normaliseApp ctx fn spine = do
  evalApp ctx fn spine

normaliseAppInEmptyFreeEnv ::
  forall builtin m.
  (MonadNorm builtin m) =>
  NamedBoundCtx ->
  ForcedValue builtin ->
  ForcedSpine builtin ->
  m (ForcedValue builtin)
normaliseAppInEmptyFreeEnv ctx fn spine = do
  runFreshFreeContextT (Proxy @builtin) $ evalApp ctx fn spine

normaliseClosureInCtx ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  ForcedBinder builtin ->
  Closure builtin ->
  m (ForcedValue builtin)
normaliseClosureInCtx ctx binder (Closure env body) = do
  let newEnv = extendEnvWithBound (boundCtxLv ctx) binder env
  eval (nameOf binder : ctx) newEnv body

normaliseClosure ::
  (MonadNorm builtin m, MonadFreeContext builtin m, MonadReadableNameContext m) =>
  ForcedBinder builtin ->
  Closure builtin ->
  m (ForcedValue builtin)
normaliseClosure binder closure = do
  ctx <- getNameContext
  normaliseClosureInCtx ctx binder closure

-----------------------------------------------------------------------------
-- Evaluation

type MonadNorm builtin m =
  ( MonadLogger m,
    NormalisableBuiltin builtin,
    PrintableBuiltin builtin
  )

instance NormalisableExpr ForcedValue Thunk where
  force = _

evalInEmptyEnv ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  Expr builtin ->
  m (ForcedValue builtin)
evalInEmptyEnv = eval mempty emptyBoundEnv

evalThunk ::
  (MonadNorm builtin m,  MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  Thunk builtin ->
  m (ForcedValue builtin)
evalThunk ctx = \case
  Forced value -> return value
  Unforced env expr -> eval ctx env expr

evalRecordAcc ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  ForcedType builtin ->
  ForcedValue builtin ->
  FieldName ->
  m (ForcedValue builtin)
evalRecordAcc ctx typ value field =
  case value of
    VRecord _typ fields -> do
      let fieldThunk = lookupRecordFieldS fields field
      evalThunk ctx fieldThunk
    _ -> return $ VRecordAcc typ value field []

eval ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  BoundEnv builtin ->
  Expr builtin ->
  m (ForcedValue builtin)
eval ctx env expr = do
  showEntry ctx env expr
  let recEval = eval ctx env
  result <- case expr of
    Hole {} -> resolutionError currentPass "Hole"
    Meta _ m -> return $ VMeta m []
    Universe _ u -> return $ VUniverse u
    BoundVar _ v -> return $ lookupIxInEnv env v
    FreeVar _ v -> lookupIdentValue ctx v
    Builtin _ b -> return $ VBuiltin b []
    Lam _ binder body -> do
      let binder' = fmap (Unforced env) binder
      return $ VLam binder' (Closure env body)
    Pi _ binder body -> do
      let binder' = fmap (Unforced env) binder
      return $ VPi binder' (Closure env body)
    Let _ bound binder body -> do
      binder' <- traverse recEval binder
      boundNormExpr <- recEval bound
      let newEnv = extendEnvWithDefined boundNormExpr binder' env
      eval ctx newEnv body
    App fun args -> do
      fun' <- recEval fun
      let args' = fmap (fmap (Unforced env)) (NonEmpty.toList args)
      evalApp ctx fun' args'
    Record _p recordType fields -> do
      recordType' <- recEval recordType
      let fields' = mapRecordFields (Unforced env) fields
      return $ VRecord recordType' $ OMap.fromList fields'
    RecordProj _p recordType record field -> do
      record' <- recEval record
      recordType' <- recEval recordType
      evalRecordAcc ctx recordType' record' field

  showExit ctx result
  return result

evalApp ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  ForcedValue builtin ->
  ForcedSpine builtin ->
  m (ForcedValue builtin)
evalApp _ctx fun [] = return fun
evalApp ctx fun args@(a : as) = do
  showApp ctx fun args
  result <- case fun of
    VMeta v spine -> return $ VMeta v (spine <> args)
    VBoundVar v spine -> return $ VBoundVar v (spine <> args)
    VFreeVar v spine -> return $ VFreeVar v (spine <> args)
    VRecordAcc recordType record field spine -> return $ VRecordAcc recordType record field (spine <> args)
    VBuiltin b spine -> evalBuiltin ctx b (spine <> args)
    VLam binder (Closure env body)
      | not (visibilityMatches binder a) ->
          visibilityError ctx fun a
      | otherwise -> do
          forcedArg <- evalThunk ctx $ argExpr a
          let newEnv = extendEnvWithDefined forcedArg binder env
          body' <- eval ctx newEnv body
          evalApp ctx body' as
    VUniverse {} -> unexpected "VUniverse"
    VPi {} -> unexpected "VPi"
    VRecord {} -> unexpected "VRecord"
  showAppExit ctx result
  return result
  where
    unexpected name = unexpectedExprError currentPass (name <+> prettyVerbose args)

evalBuiltin ::
  (MonadNorm builtin m, MonadFreeContext builtin m) =>
  NamedBoundCtx ->
  builtin ->
  ForcedSpine builtin ->
  m (ForcedValue builtin)
evalBuiltin ctx b spine
  | not (isTypeClassOp b) = case evalScheme b of
      StandardEvaluation evalFn -> case getExpr accessSpine spine of
        Nothing -> return $ VBuiltin b spine
        Just args -> do
          result <- evalFn args
          case result of
            FullyEvaluated value -> return value
            PartiallyEvaluated thunk -> evalThunk ctx thunk
            Unevaluable _args -> return $ VBuiltin b spine
      Derived ident -> do
        value <- lookupIdentValue ctx ident
        evalApp ctx value spine
      None -> return $ VBuiltin b spine
  | otherwise = do
      (inst, remainingArgs) <- findInstanceArg b spine
      forcedInst <- evalThunk ctx inst
      evalApp ctx forcedInst remainingArgs

lookupIdentValue ::
  forall builtin m. (MonadFreeContext builtin m, NormalisableBuiltin builtin) =>
  NamedBoundCtx ->
  Identifier ->
  m (ForcedValue builtin)
lookupIdentValue ctx ident = do
  decl <- getDeclEntry (Proxy @builtin) ident
  case decl of
    DefFunction _ _ _ _ value -> eval ctx emptyBoundEnv value
    _ -> return $ VFreeVar ident []

findInstanceArg :: (MonadLogger m, Show op) => op -> [GenericArg a] -> m (a, [GenericArg a])
findInstanceArg op = \case
  (InstanceArg _ inst : xs) -> return (inst, xs)
  (_ : xs) -> findInstanceArg op xs
  [] -> developerError $ "Malformed type class operation:" <+> pretty (show op)

-----------------------------------------------------------------------------
-- Other

currentPass :: Doc ()
currentPass = "normalisation by evaluation"

showEntry :: (MonadNorm builtin m) => NamedBoundCtx -> BoundEnv builtin -> Expr builtin -> m ()
showEntry _ _ _ = return ()

showExit :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> m ()
showExit _ _ = return ()

{-
showEntry :: (MonadNorm builtin m) => NamedBoundCtx -> BoundEnv builtin -> Expr builtin -> m ()
showEntry _ctx boundEnv expr = do
  logDebug MaxDetail $ "nbe-entry" <+> prettyFriendly (WithContext expr (boundEnvToCtx boundEnv)) -- <+> "   (ctx =" <+> pretty ctx <> "," <+> "boundEnv =" <+> prettyFriendly (WithContext boundEnv ctx) <+> ")"
  -- logDebug MidDetail $ "nbe-entry" <+> prettyFriendly (WithContext expr (boundEnvToCtx boundEnv)) <+> "   { boundEnv =" <+> prettyFriendly boundEnv <+> "}"
  -- logDebug MidDetail $ "nbe-entry" <+> prettyVerbose expr <+> "   { boundEnv=" <+> prettyVerbose boundEnv <+> "}"
  incrCallDepth
  return ()

showExit :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> m ()
showExit ctx result = do
  decrCallDepth
  -- logDebug MidDetail $ "nbe-exit" <+> prettyVerbose result
  logDebug MaxDetail $ "nbe-exit" <+> prettyFriendly (WithContext result ctx)
  return ()
-}

showApp :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> ForcedSpine builtin -> m ()
showApp _ _ _ = return ()

showAppExit :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> m ()
showAppExit _ _ = return ()

{-
showApp :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> ForcedSpine builtin -> m ()
showApp _ctx fun spine = do
  logDebug MaxDetail $ "nbe-app:" <+> prettyVerbose fun <+> "@" <+> prettyVerbose spine
  incrCallDepth
  return ()

showAppExit :: (MonadNorm builtin m) => NamedBoundCtx -> ForcedValue builtin -> m ()
showAppExit _ctx result = do
  decrCallDepth
  logDebug MaxDetail $ "nbe-app-exit:" <+> prettyVerbose result
  return ()
-}

visibilityError ::
  (HasCallStack, MonadNorm builtin m) =>
  NamedBoundCtx ->
  ForcedValue builtin ->
  ForcedArg builtin ->
  m b
visibilityError ctx fun arg = do
  let funDoc = prettyFriendly (WithContext fun ctx)
  let argsDoc = prettyFriendly (WithContext (argExpr arg) ctx)
  let visDoc = pretty (visibilityOf arg)
  developerError $
    unexpectedExpr currentPass (visDoc <+> "arg" <+> squotes argsDoc) <+> "Does not match function's visibility:" <> line <> indent 2 funDoc
-}

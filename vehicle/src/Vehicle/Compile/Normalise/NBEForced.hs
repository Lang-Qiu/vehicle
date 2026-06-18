{-# OPTIONS_GHC -Wno-orphans #-}

module Vehicle.Compile.Normalise.NBEForced
  ( eval,
    forceApp,
    findInstanceArg,
  )
where

import Data.Bifunctor (Bifunctor (..))
import Data.Data (Proxy (..))
import Data.List.NonEmpty as NonEmpty (NonEmpty (..), toList)
import Data.Map.Ordered qualified as OMap
import GHC.Stack (HasCallStack)
import Vehicle.Compile.Normalise.BuiltinForced
import Vehicle.Compile.Normalise.TypedValueForced
import Vehicle.Compile.Prelude
import Vehicle.Data.Code.ForcedValue
import Vehicle.Data.Variable.Bound.Context.Name (prettyFriendlyInCtx)
import Vehicle.Data.Variable.Bound.Context.Name.Class (MonadNameContext)
import Vehicle.Data.Variable.Free.Context.Class (MonadFreeContext (..))

-- NOTE: there is no evaluatation to NF in this file. To do it
-- efficiently you should just evaluate to WHNF and then recursively
-- evaluate as required.

-----------------------------------------------------------------------------
-- Specialised methods for when the normalised builtins is the same as the
-- unnormalised builtins and has the standard set of datatypes.

-----------------------------------------------------------------------------
-- Evaluation

type MonadNorm builtin m =
  ( MonadLogger m,
    NormalisableBuiltin builtin,
    MonadFreeContext builtin m,
    MonadNameContext m
  )

forceThunk ::
  (MonadNorm builtin m, TypedEvalScheme typedExpr builtin m) =>
  Thunk builtin ->
  m typedExpr
forceThunk = \case
  Forced value -> patternMatch value
  Unforced env expr -> eval env expr

eval ::
  forall typedExpr builtin m.
  (MonadNorm builtin m, TypedEvalScheme typedExpr builtin m) =>
  BoundEnv builtin ->
  Expr builtin ->
  m typedExpr
eval env expr = do
  showEntry env expr
  result <- case expr of
    Hole {} -> resolutionError currentPass "Hole"
    -- Always handlable
    BoundVar _ v -> forceBoundVar env v
    FreeVar _ v -> forceFreeVar v
    Builtin _ b -> forceBuiltin b []
    Meta _ m -> forceMeta m []
    Let _ bound binder body -> forceLet env bound binder body
    RecordProj _ typ record field -> forceRecordAcc env typ record field
    App fun args -> forceApp env (Unforced env fun) (fmap (fmap (Unforced env)) args)
    -- Possibly handled
    Universe _ u -> case handleUniverse (Proxy @builtin) of
      Just handler -> handler u
      Nothing -> developerError "ill-typed Universe"
    Lam _ binder body -> case handleLam @typedExpr @builtin of
      Just handler -> handler (fmap (Unforced env) binder) (Closure env body)
      Nothing -> developerError "ill-typed Lam"
    Pi _ binder body -> case handlePi @typedExpr @builtin of
      Just handler -> handler (fmap (Unforced env) binder) (Closure env body)
      Nothing -> developerError "ill-typed Pi"
    Record _p recordType fields -> case handleRecord @typedExpr @builtin of
      Just handler -> handler (Unforced env recordType) $ OMap.fromList $ fmap (second (Unforced env)) fields
      Nothing -> developerError "ill-typed Record"

  showExit result
  return result

forceApp ::
  (MonadNorm builtin m, TypedEvalScheme typedExpr builtin m) =>
  BoundEnv builtin ->
  Thunk builtin ->
  NonEmpty (ForcedArg builtin) ->
  m typedExpr
forceApp env fun args@(a :| as) = do
  forcedFun <- forceThunk fun
  showApp forcedFun args
  showAppExit $ case forcedFun of
    VFunctionBuiltin b spine ->
      forceBuiltin b (spine <> NonEmpty.toList args)
    VFunctionFreeVar v spine ->
      handleFreeVar v (spine <> NonEmpty.toList args)
    VFunctionMeta v spine ->
      forceMeta v (spine <> NonEmpty.toList args)
    VFunctionBoundVar v spine ->
      handleBoundVar v (spine <> NonEmpty.toList args)
    VFunctionRecordAcc recordType record field spine ->
      handleRecordAcc recordType record field (spine <> NonEmpty.toList args)
    VFunctionLam binder closure
      | not (visibilityMatches binder a) ->
          visibilityError fun a
      | otherwise -> do
          let body = extendClosure closure binder (argExpr a)
          case as of
            a' : as' -> forceApp env body (a' :| as')
            _ -> forceThunk body

forceLet ::
  (TypedEvalScheme typedExpr builtin m, MonadNorm builtin m) =>
  BoundEnv builtin ->
  Expr builtin ->
  Binder builtin ->
  Expr builtin ->
  m typedExpr
forceLet env bound binder body = do
  let boundNormExpr = Unforced env bound
  let newBoundEnv = extendEnvWithDefined boundNormExpr binder env
  eval newBoundEnv body

forceRecordAcc ::
  (TypedEvalScheme typedExpr builtin m, MonadNorm builtin m) =>
  BoundEnv builtin ->
  Type builtin ->
  Expr builtin ->
  FieldName ->
  m typedExpr
forceRecordAcc env recordType record field = do
  record' <- eval env record
  case record' of
    VRecordRecord _ fields -> do
      let fieldValue = lookupRecordFieldS fields field
      forceThunk fieldValue
    _ -> handleRecordAcc (Unforced env recordType) record' field []

forceBoundVar ::
  forall typedExpr builtin m.
  (TypedEvalScheme typedExpr builtin m, MonadNorm builtin m) =>
  BoundEnv builtin ->
  Ix ->
  m typedExpr
forceBoundVar env ix = forceThunk $ lookupIxInEnv env ix

forceFreeVar ::
  forall typedExpr builtin m.
  (TypedEvalScheme typedExpr builtin m, MonadNorm builtin m) =>
  Identifier ->
  m typedExpr
forceFreeVar ident = do
  decl <- getDeclEntry (Proxy @builtin) ident
  case decl of
    DefFunction _ _ _ _ value -> eval emptyBoundEnv value
    _ -> handleFreeVar ident []

{-
evalBuiltin ::
  (MonadNorm builtin m) =>
  builtin ->
  ForcedSpine builtin ->
  m (ForcedValue builtin)
evalBuiltin b spine
  | not (isTypeClassOp b) = case evalScheme b of
      StandardEvaluation evalFn -> case getExpr accessSpine spine of
        Nothing -> return $ VBuiltin b spine
        Just args -> do
          result <- evalFn args
          case result of
            FullyEvaluated value -> return value
            PartiallyEvaluated thunk -> forceThunk thunk
            Unevaluable _args -> return $ VBuiltin b spine
      Derived ident -> do
        value <- lookupIdentValue ident
        evalApp value spine
      None -> return $ VBuiltin b spine
  | otherwise = do
      (inst, remainingArgs) <- findInstanceArg b spine
      forcedInst <- forceThunk inst
      evalApp forcedInst remainingArgs
-}
findInstanceArg :: (MonadLogger m, Show op) => op -> [GenericArg a] -> m (a, [GenericArg a])
findInstanceArg op = \case
  (InstanceArg _ inst : xs) -> return (inst, xs)
  (_ : xs) -> findInstanceArg op xs
  [] -> developerError $ "Malformed type class operation:" <+> pretty (show op)

-----------------------------------------------------------------------------
-- Other

currentPass :: Doc ()
currentPass = "normalisation by evaluation"

showEntry :: (MonadNorm builtin m) => BoundEnv builtin -> Expr builtin -> m ()
showEntry _ _ = return ()

showExit :: (MonadLogger m) => forcedExpr -> m ()
showExit _ = return ()

{-
showEntry :: (MonadNorm builtin m) => BoundEnv builtin -> Expr builtin -> m ()
showEntry _ctx boundEnv expr = do
  logDebug MaxDetail $ "nbe-entry" <+> prettyFriendly (WithContext expr (boundEnvToCtx boundEnv)) -- <+> "   (ctx =" <+> pretty ctx <> "," <+> "boundEnv =" <+> prettyFriendly (WithContext boundEnv ctx) <+> ")"
  -- logDebug MidDetail $ "nbe-entry" <+> prettyFriendly (WithContext expr (boundEnvToCtx boundEnv)) <+> "   { boundEnv =" <+> prettyFriendly boundEnv <+> "}"
  -- logDebug MidDetail $ "nbe-entry" <+> prettyVerbose expr <+> "   { boundEnv=" <+> prettyVerbose boundEnv <+> "}"
  incrCallDepth
  return ()

showExit :: (MonadNorm builtin m) => ForcedValue builtin -> m ()
showExit ctx result = do
  decrCallDepth
  -- logDebug MidDetail $ "nbe-exit" <+> prettyVerbose result
  logDebug MaxDetail $ "nbe-exit" <+> prettyFriendly (WithContext result ctx)
  return ()
-}

showApp ::
  (MonadNorm builtin m) =>
  FunctionExpr builtin ->
  NonEmpty (ForcedArg builtin) ->
  m ()
showApp _ _ = return ()

showAppExit :: (MonadLogger m) => m typedExpr -> m typedExpr
showAppExit = id

{-
showApp :: (MonadNorm builtin m) => ForcedValue builtin -> ForcedSpine builtin -> m ()
showApp _ctx fun spine = do
  logDebug MaxDetail $ "nbe-app:" <+> prettyVerbose fun <+> "@" <+> prettyVerbose spine
  incrCallDepth
  return ()

showAppExit :: (MonadNorm builtin m) => ForcedValue builtin -> m ()
showAppExit _ctx result = do
  decrCallDepth
  logDebug MaxDetail $ "nbe-app-exit:" <+> prettyVerbose result
  return ()
-}

visibilityError ::
  (HasCallStack, MonadNorm builtin m) =>
  Thunk builtin ->
  ForcedArg builtin ->
  m b
visibilityError fun arg = do
  funDoc <- prettyFriendlyInCtx fun
  argsDoc <- prettyFriendlyInCtx (argExpr arg)
  let visDoc = pretty (visibilityOf arg)
  developerError $
    unexpectedExpr currentPass (visDoc <+> "arg" <+> squotes argsDoc) <+> "Does not match function's visibility:" <> line <> indent 2 funDoc

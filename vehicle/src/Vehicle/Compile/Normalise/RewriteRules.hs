module Vehicle.Compile.Normalise.RewriteRules where

{-

-- | An optimised evaluation procedure for `At` that attempts to minimise the
-- amount of work needed by deferring evaluation of operations until after indexing.
-- For example `(xs + ys) ! i` becomes `xs ! i + ys ! i`.
evalAtTensor ::
  forall expr thunk builtin m.
  (MonadNormBuiltin m, PrintableBuiltin builtin, NormalisableExpr expr thunk, HasTensorLiterals expr builtin, HasLiftableTensorOperations expr thunk builtin, BuiltinHasListLiterals builtin, BuiltinHasIndexLiterals builtin, HasTensorExpr expr thunk builtin, BuiltinHasForeach builtin) =>
  NamedBoundCtx ->
  EvalSimple expr thunk AtTensorArgs builtin m
evalAtTensor ctx args@(AtTensorArgs t d ds tensor index) = do
  let forcedTensor = force tensor
  let maybeResult =
              goOp1 forcedTensor liftableTensorOp1s
          <|> goOp2 forcedTensor liftableTensorOp2s
          <|> goForeach forcedTensor
  case maybeResult of
    Nothing -> unoptimisedEvalAtTensor args
    Just result -> PartiallyEvaluated . exprToArg <$> result
  where
    recEvalAt :: thunk builtin -> expr builtin
    recEvalAt ys = mkExpr accessAtTensor (AtTensorArgs t d ds ys index)

    goOp1 :: expr builtin -> [TensorOpEvalData expr thunk TensorOp1Args builtin] -> Maybe (m (expr builtin))
    goOp1 forcedTensor = \case
      (accessOp1, _) : remainingOp1s -> case getExpr accessOp1 forcedTensor of
        Just (TensorOp1Args _ xs) -> Just $ do
          let xsi = exprToArg $ recEvalAt xs
          return $ mkExpr accessOp1 (TensorOp1Args ds xsi)
        _ -> goOp1 forcedTensor remainingOp1s
      [] -> Nothing

    goOp2 :: expr builtin -> [TensorOpEvalData expr thunk TensorOp2Args builtin] -> Maybe (m (expr builtin))
    goOp2 forcedTensor = \case
      (accessOp2, _) : remainingOps2 -> case getExpr accessOp2 forcedTensor of
        Just (TensorOp2Args _ xs ys) -> Just $ do
          let xsi = exprToArg $ recEvalAt xs
          let ysi = exprToArg $ recEvalAt ys
          return $ mkExpr accessOp2 $ TensorOp2Args ds xsi ysi
        _ -> goOp2 forcedTensor remainingOps2
      _ -> Nothing

    goForeach :: expr builtin -> Maybe (m (expr builtin))
    goForeach forcedTensor = case getExpr accessForeachTensor forcedTensor of
      Just (ForeachTensorArgs _ _ _ fn) -> Just $ do
        evalApp ctx fn [explicit index]
      _ -> Nothing

-- | An optimised evaluation procedure for `Foreach` that attempts to minimise the
-- amount of work needed by lifting operations to higher-tensor levels.
-- For example `foreach i . xs ! i + ys ! i` becomes `xs + ys`.
fuseReduceAndForeachTensor ::
  forall m expr thunk builtin.
  (MonadLogger m, PrintableBuiltin builtin, Quote (expr builtin) (Expr builtin), HasBuiltinConstructor expr thunk, HasLambdaConstructor expr thunk Closure, NormalisableBuiltin builtin, BuiltinHasNatType builtin, BuiltinHasIndexLiterals builtin, BuiltinHasForeach builtin, BuiltinHasTensors builtin, BuiltinHasListLiterals builtin, BuiltinHasNatLiterals builtin, BuiltinHasBoolLiterals builtin, HasTensorLiterals expr builtin, HasLiftableTensorOperations expr thunk builtin) =>
  NamedBoundCtx ->
  expr builtin ->
  m (Maybe (thunk builtin, thunk builtin))
fuseReduceAndForeachTensor ctx value = do
  fusionEnter ctx value
  fusionExit ctx =<< case getExpr accessForeachTensor value of
    Just (ForeachTensorArgs typ d _ (getExpr accessForcedLamC -> Just (binder, Closure env body))) -> do
      let lv = boundCtxLv ctx
      let newEnv = extendEnvWithBound lv binder env
      let newCtx = nameOf binder : ctx
      body' <- eval newCtx newEnv body
      case getExpr accessReduceAnd body' of
        Just (TensorReductionArgs (tensorDims :: thunk builtin) tensor) -> do
          (newDims, newTensor) <- fromMaybe (tensorDims, tensor) <$> fuseReduceAndForeachTensor @m @expr @thunk newCtx (force tensor)
          let newTensor' = quote @(expr builtin) mempty (lv + 1) (force newTensor)
          let newLam = mkExpr accessForcedLamC (binder, Closure (namedBoundContextToEnv ctx) newTensor')
          let newForeachArgs = ForeachTensorArgs typ d newDims newLam
          newBody' <- evalForeachTensor newCtx newForeachArgs
          return $ Just (exprToArg $ IDimCons d newDims, exprToArg newBody')
        _ -> return Nothing
    _ -> return Nothing
-}

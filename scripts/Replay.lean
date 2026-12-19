import LeanChecker

/-! Run the pinned Lean checker's own per-module replay, in small groups.
Each call loads the module's imports and checks its compiled declarations
again in the kernel. Print completion only after replay succeeds. -/
#eval show IO Unit from do
  let some batch ← IO.getEnv "LEANREGRET_MODULES"
    | throw <| IO.userError "run via lake env python3 scripts/replay.py"
  for name in batch.splitOn " " do
    if name.isEmpty then throw <| IO.userError "empty module name"
    replayFromImports name.toName
    IO.println s!"replayed {name}"

import Lean

/-!
Run via scripts/check_books.sh. Transfer the original Lean expressions through
a temporary module data file. Each checkout loads only its own imports.
-/

open Lean

-- These four helper names disappeared when their definitions moved to the core.
-- Inline the pinned ONS recursion and three literal proofs before export.
private def inlineHelpers (env : Environment) (value : Expr) : Expr :=
  value.replace fun e => do
    let .const n us := e | none
    guard (n == `LeanOCO.Chapter04.ons._f || n == `LeanOCO.Chapter02.LowerModelOn._proof_1 ||
      n == `LeanOptML.Chapter10.GoodDirection._proof_1 || n == `LeanOCO.Chapter07.rectAtom._proof_1)
    let c ← env.find? n
    return (← c.value? (allowOpaque := true)).instantiateLevelParams c.levelParams us

-- Kernel projections in the five generated casesOn definitions require the
-- inductive's name. The chapter names are now reducible abbreviations.
private def fixProjections (value : Expr) : Expr :=
  value.replace fun e => do
    let .proj n i x := e | none
    let target ← [(`LeanOCO.Chapter02.IsProjection, `LeanOptimization.IsProjection),
      (`LeanOCO.IsWeightedProjection, `LeanOptimization.Adaptive.IsWeightedProjection),
      (`LeanOCO.Chapter04.IsONSRun, `LeanOptimization.OnlineNewton.IsONSRun),
      (`LeanOCO.Chapter05.IsDiagRun, `LeanOptimization.Adaptive.IsDiagRun),
      (`LeanOCO.Chapter05.IsFullRun, `LeanOptimization.Adaptive.IsFullRun)].lookup n
    return .proj target i x

def main (args : List String) : IO Unit := do
  let [mode, path] := args | throw <| IO.userError "Run via scripts/check_books.sh"
  let env ← importModules #[{module := `LeanOCO}, {module := `LeanOptML}] {}
  if mode == "export" then
    let mut constants := #[]
    for (name, info) in env.constants do
      unless ((`LeanOCO).isPrefixOf name || (`LeanOptML).isPrefixOf name) && !name.isInternal do
        continue
      let .defnInfo v := info | continue
      constants := constants.push (.defnInfo { v with value := inlineHelpers env v.value })
    saveModuleData path `OriginalBooks {
      (default : ModuleData) with constants, constNames := constants.map (·.name) }
    return
  unless mode == "check" do throw <| IO.userError "Run via scripts/check_books.sh"
  let (old, _) ← readModuleData path
  unless old.constants.size == 646 do throw <| IO.userError "Expected 646 original definitions"
  let mut moved := 0
  for info in old.constants do
    let .defnInfo v := info | throw <| IO.userError "Expected definition"
    let some (.defnInfo w) := env.find? v.name
      | throw <| IO.userError s!"Missing definition: {v.name}"
    if Expr.equal v.value w.value then continue
    let value := fixProjections v.value
    let .ok ty := Kernel.check env {} value
      | throw <| IO.userError s!"Kernel could not check original definition: {v.name}"
    unless Kernel.isDefEqGuarded env {} ty w.type && Kernel.isDefEqGuarded env {} value w.value do
      throw <| IO.userError s!"Changed definition: {v.name}"
    moved := moved + 1
  IO.println s!"Checked {old.constants.size} original definition bodies ({moved} by reduction)."

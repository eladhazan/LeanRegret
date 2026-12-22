import Lean

/-!
Run via scripts/check_books.sh. Transfer the original Lean expressions through
a temporary module data file. Each checkout loads only its own imports.
The transfer file is data, never imported as declarations. The kernel checks
the original types against the current environment.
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

private def sharedStructures : List (Name × Name) :=
  [(`LeanOCO.Chapter02.IsProjection, `LeanOptimization.IsProjection),
   (`LeanOCO.IsWeightedProjection, `LeanOptimization.Adaptive.IsWeightedProjection),
   (`LeanOCO.Chapter04.IsONSRun, `LeanOptimization.OnlineNewton.IsONSRun),
   (`LeanOCO.Chapter05.IsDiagRun, `LeanOptimization.Adaptive.IsDiagRun),
   (`LeanOCO.Chapter05.IsFullRun, `LeanOptimization.Adaptive.IsFullRun)]

-- Kernel projections in the five generated casesOn definitions require the
-- inductive's name. The chapter names are now reducible abbreviations.
private def fixProjections (value : Expr) : Expr :=
  value.replace fun e => do
    let .proj n i x := e | none
    return .proj (← sharedStructures.lookup n) i x

-- Fifteen original projection theorems became aliases. Accept only a direct
-- reference to the corresponding field of the shared structure.
private def sameTheoremKind (old now : ConstantInfo) : Bool := Id.run do
  if old.isTheorem == now.isTheorem then return true
  let .defnInfo v := now | return false
  let some target := sharedStructures.lookup old.name.getPrefix | return false
  let field := old.name.replacePrefix old.name.getPrefix target
  return Expr.equal v.value (mkConst field (old.levelParams.map Level.param))

-- Definitional equality skips the names and visibility of arguments. Preserve
-- those at the call site, ignoring only the provenance of hygienic names.
private def binders : Expr → List (Name × Bool × BinderInfo)
  | .forallE n _ b k => (n.eraseMacroScopes, n.hasMacroScopes, k) :: binders b
  | .mdata _ b => binders b
  | .letE _ _ _ b _ => binders b
  | _ => []

private def compatible (env : Environment) (old now : ConstantVal) : Bool :=
  old.name == now.name && old.levelParams == now.levelParams &&
    binders old.type == binders now.type &&
    (Kernel.check env {} old.type).isOk &&
    Kernel.isDefEqGuarded env {} old.type now.type

private def selfTest : IO Unit := do
  let env ← importModules #[{module := `Init}] {}
  let nat := mkConst ``Nat
  let sig := fun n k t => ConstantVal.mk `sample [] (mkForall n k nat t)
  let old := sig `x .default nat
  let generated := fun ctx => sig (addMacroScope ctx `x 1) .implicit nat
  let underLet := fun k => ConstantVal.mk `sample []
    (.letE `Y (mkSort Level.one) nat (mkForall `n k (mkBVar 0) nat) false)
  unless compatible env (underLet .default) (sig `n .default nat) do
    throw <| IO.userError "Rejected unchanged arguments under a let"
  if compatible env (underLet .default) (underLet .implicit) then
    throw <| IO.userError "Accepted an implicit argument under a let"
  let idNat := mkApp (mkLambda `T .default (mkSort Level.one) (mkBVar 0)) nat
  unless compatible env old (sig `x .default idNat) &&
      compatible env (generated `Before) (generated `After) do
    throw <| IO.userError "Rejected reduction or a change of macro scope"
  for bad in [sig `y .default nat, sig `x .implicit nat, sig `x .default (mkConst ``Bool),
              { old with name := `renamed }, { old with levelParams := [`u] }] do
    if compatible env old bad then throw <| IO.userError s!"Accepted changed API: {bad.name}"
  IO.println "Passed kernel and call-site compatibility tests."

def main (args : List String) : IO Unit := do
  if args == ["self-test"] then return ← selfTest
  let [mode, path] := args | throw <| IO.userError "Run via scripts/check_books.sh"
  let env ← importModules #[{module := `LeanOCO}, {module := `LeanOptML}] {}
  if mode == "export" then
    let mut constants := #[]
    for (name, info) in env.constants do
      unless ((`LeanOCO).isPrefixOf name || (`LeanOptML).isPrefixOf name) && !name.isInternal do
        continue
      let entry := match info with
        | .defnInfo v => ConstantInfo.defnInfo { v with value := inlineHelpers env v.value }
        | .thmInfo v => .thmInfo { v with type := inlineHelpers env v.type }
        | other => other
      constants := constants.push entry
    saveModuleData path `OriginalBooks {
      (default : ModuleData) with constants, constNames := constants.map (·.name) }
    return
  unless mode == "check" do throw <| IO.userError "Run via scripts/check_books.sh"
  let (old, _) ← readModuleData path
  unless old.constants.size == 2662 do throw <| IO.userError "Expected 2662 original declarations"
  let mut seen : NameSet := {}
  let mut theorems := 0
  let mut defs := 0
  let mut moved := 0
  for info in old.constants do
    if seen.contains info.name then throw <| IO.userError s!"Duplicate name: {info.name}"
    seen := seen.insert info.name
    let some now := env.find? info.name
      | throw <| IO.userError s!"Missing declaration: {info.name}"
    unless sameTheoremKind info now do
      throw <| IO.userError s!"Changed theorem kind: {info.name}"
    unless compatible env info.toConstantVal now.toConstantVal do
      throw <| IO.userError s!"Changed type, universe parameters or binders: {info.name}"
    if info.isTheorem then theorems := theorems + 1
    let .defnInfo v := info | continue
    defs := defs + 1
    let .defnInfo w := now | throw <| IO.userError s!"Missing definition: {v.name}"
    if Expr.equal v.value w.value then continue
    let value := fixProjections v.value
    let .ok ty := Kernel.check env {} value
      | throw <| IO.userError s!"Kernel could not check original definition: {v.name}"
    unless Kernel.isDefEqGuarded env {} ty w.type && Kernel.isDefEqGuarded env {} value w.value do
      throw <| IO.userError s!"Changed definition: {v.name}"
    moved := moved + 1
  unless theorems == 1878 && defs == 646 do
    throw <| IO.userError "Expected 1878 original theorems and 646 definitions"
  IO.println s!"Checked {old.constants.size} original types and call signatures ({theorems} theorems)."
  IO.println s!"Checked {defs} original definition bodies ({moved} by reduction)."

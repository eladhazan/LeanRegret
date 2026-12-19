import LeanOptML
import LeanOCO
import Lean.Util.FoldConsts

/-!
Run from a built OptML pilot with the full LeanOCO root available.
Traverse dependencies of both statements and proof bodies, including
local helpers. Print each reachable public book theorem once. Counts
include generated lemmas, and are distinct from chapter theorem counts.
-/

open Lean

private def inBook (n : Name) : Bool :=
  let n := privateToUserName n
  (`LeanOCO).isPrefixOf n || (`LeanOptML).isPrefixOf n
private def inLib (n : Name) : Bool := (`LeanOptimization).isPrefixOf (privateToUserName n)

run_cmd do
  let env ← getEnv
  let mut inverse : NameMap (List Name) := {}
  let mut todo := []
  for (n, info) in env.constants do
    if inBook n then
      for d in info.getUsedConstantsAsSet do
        if inLib d then todo := n :: todo
        if inBook d then inverse := inverse.insert d (n :: ((inverse.find? d).getD []))
  let mut oco : Nat := 0
  let mut opt : Nat := 0
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := env.find? n then
      if info.isTheorem && !n.isInternal && !isPrivateName n then
        if (`LeanOCO).isPrefixOf n then oco := oco + 1 else opt := opt + 1
        IO.println s!"USES {n}"
    todo := ((inverse.find? n).getD []) ++ todo
  logInfo m!"LeanOCO {oco}, LeanOptML {opt}, total {oco + opt} theorem declarations."

import OptMLSolutions
import Lean.Util.CollectAxioms

/-! Resolve every exercise reference and inspect the transitive dependencies
of every public theorem in the exercise namespace, including unlisted helpers. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rows := (← IO.FS.readFile "docs/OptMLSolutions/exercises.tsv").trimAscii.toString.splitOn "\n"
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut references : Nat := 0
  for row in rows do
    let [id, _, names, _] := row.splitOn "\t"
      | throwError "Malformed verification record"
    let mut hasTheorem := false
    for ref in names.splitOn " " do
      let n := ("OptMLSolutions." ++ ref).toName
      let some info := env.find? n | throwError "Unknown declaration {n} in {id}"
      if info.isTheorem then
        hasTheorem := true
        seen := seen.insert n
      else throwError "Expected a theorem {n} for {id}"
      references := references + 1
    unless hasTheorem do throwError "No theorem for exercise {id}"
  unless rows.length == 28 do throwError "Unexpected number of records"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (n, info) in env.constants do
    if (`OptMLSolutions).isPrefixOf n && info.isTheorem && !n.isInternal then
      let extra := (← collectAxioms n).filter fun a => !allowed.contains a
      unless extra.isEmpty do throwError "{n} depends on {extra}"
      checked := checked.insert n
  for n in seen do
    unless checked.contains n do throwError "Unaudited reference {n}"
  logInfo m!"{rows.length} exercises, {references} references, {seen.toList.length} distinct indexed theorems. Audited {checked.toList.length} public theorem declarations."

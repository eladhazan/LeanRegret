import OCOSolutions
import Lean.Util.FoldConsts

/- Follow the exercise statements through local definitions, including the
auxiliary definitions Lean generates for recursive functions. Proof terms are
free to change. The separate axiom and dependency checks inspect the proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rows := (← IO.FS.readFile "docs/OCOSolutions/exercises.tsv").trimAscii.toString.splitOn "\n"
  let mut index : NameMap (List String) := {}
  let mut todo : List Name := []
  for row in rows do
    let [id, _, names, _, _, _] := row.splitOn "\t"
      | throwError "Malformed exercise record"
    for ref in names.splitOn " " do
      let n := ("OCOSolutions." ++ ref).toName
      index := index.insert n (id :: index.getD n [])
      todo := n :: todo
  let roots := [`OCOSolutions, `LeanOCO, `LeanOptML, `LeanOptimization, `LeanRegret]
  let render := fun (e : Expr) => (repr e).pretty 1000000 |>.replace "\n" " "
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    unless roots.any (·.isPrefixOf (privateToUserName n)) do continue
    let some info := env.find? n | throwError "Unknown declaration {n}"
    todo := info.type.getUsedConstants.toList ++ todo
    let ids := (index.getD n []).reverse
    let label := if ids.isEmpty then "-" else String.intercalate "," ids
    let signature := s!"{info.levelParams}\t{render info.type}"
    if let .defnInfo v := info then
      IO.println s!"API\t{n}\t{label}\tdef\t{signature}\t{render v.value}"
      todo := v.value.getUsedConstants.toList ++ todo
    else if !ids.isEmpty then
      unless info.isTheorem do throwError "Expected a theorem or definition for {n}"
      IO.println s!"API\t{n}\t{label}\ttheorem\t{signature}"

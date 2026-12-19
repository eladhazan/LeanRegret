import LeanOCO
import LeanOptML
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants do
    if ((`LeanOCO).isPrefixOf name || (`LeanOptML).isPrefixOf name) && !name.isInternal then
      if let .defnInfo v := info then
        let ty := (repr v.value).pretty 1000000 |>.replace "\n" " "
        IO.println s!"{name}\t{ty}"

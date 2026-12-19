"""Compare public declarations of two built checkouts using their own Lean environment."""
import argparse
import subprocess
from pathlib import Path


def inventory(root, namespace):
    source = """import BOOK
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants do
    if (`BOOK).isPrefixOf name && !name.isInternal then
      let ty := (repr info.type).pretty 1000000 |>.replace "\\n" " "
      IO.println s!"API\\t{name}\\t{info.levelParams}\\t{ty}"
""".replace("BOOK", namespace)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=root, input=source,
                            text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout or "Lean failed")
    entries = {}
    for line in result.stdout.splitlines():
        if line.startswith("API\t"):
            _, name, signature = line.split("\t", 2)
            if name in entries:
                raise SystemExit(f"duplicate entry: {name}")
            entries[name] = signature
    if not entries:
        raise SystemExit(f"no {namespace} declarations imported from {root}")
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("book", choices=["LeanOCO", "LeanOptML"])
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    old, new = (inventory(repo, args.book) for repo in (args.before, args.after))
    removed = old.keys() - new.keys()
    added = new.keys() - old.keys()
    changed = {k for k in old.keys() & new.keys() if old[k] != new[k]}
    for kind, names in [("removed", removed), ("changed", changed), ("added", added)]:
        for name in sorted(names):
            print(kind, name)
    print(f"{args.book}: {len(old)} baseline declarations, {len(removed)} removed, "
          f"{len(changed)} changed types, {len(added)} additions")
    if removed or changed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

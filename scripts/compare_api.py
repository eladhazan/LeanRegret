"""Compare public declarations of two built checkouts using their own Lean environment."""
import argparse
import hashlib
import re
import subprocess
from pathlib import Path


# Lean 4.35 repr uses nested mkNum/mkStr applications for generated names.
# Retain the binder kind, constructors and base name. Only the module,
# source stamp and local index after «_@» may vary. Nested expansions have
# additional _hygCtx markers. Never match constants, values or binder modes.
MACRO_BINDER = re.compile(
    r'(?P<head>Lean\.Expr\.(?:forallE|lam|letE) (?:\(Lean\.Name\.mk(?:Num|Str) )+`[\w.]+\.«_@»\.)'
    r'(?P<scope>[\w.]+(?: (?:\d+|"[\w.]+")\))* \d+)\) "_hygCtx"\) "_hyg"\) (?P<idx>\d+)\)'
)


def literal_proof(name, signature):
    # Sharing the two model definitions moved Lean's generated proof of
    # (1+1).AtLeastTwo. Match only its use in the real numeral 2, once per
    # named equation. The underlying formulae are also tested by reduction.
    if name == "LeanOCO.Chapter02.contractionRidge.eq_1":
        new, old = "LeanOCO.Chapter02.ridgeObjective", "LeanOCO.Chapter02.LowerModelOn"
    elif name in {"LeanOptML.Chapter10.preconditioned.eq_2",
                  "LeanOptML.Chapter10.preconditioned.eq_def"}:
        new, old = "LeanOptML.Chapter10.preconditioned", "LeanOptML.Chapter10.GoodDirection"
    else:
        return signature
    numeral = ("(Lean.Expr.const `instOfNatAtLeastTwo [Lean.Level.zero]) "
               "(Lean.Expr.const `Real [])) (Lean.Expr.lit (Lean.Literal.natVal 2))) "
               "(Lean.Expr.const `Real.instNatCast [])) (Lean.Expr.const `{}._proof_1 [])")
    return signature.replace(numeral.format(new), numeral.format(old), 1)


def stable_signature(name, signature):
    """Compare two built book interfaces without source-dependent scopes."""
    return MACRO_BINDER.sub(r'\g<head>*', literal_proof(name, signature))


def historical_signature(name, signature, scopes):
    """Restore binder metadata only when the two signatures otherwise agree."""
    signature = literal_proof(name, signature)
    if not scopes:
        return signature
    old = iter(scopes)

    def restore(m):
        scope, idx = next(old).rsplit(" ", 1)
        return f'{m["head"]}{scope}) "_hygCtx") "_hyg") {idx})'

    try:
        restored = MACRO_BINDER.sub(restore, signature)
    except StopIteration:
        return signature
    if next(old, None) or stable_signature(name, restored) != stable_signature(name, signature):
        return signature
    return restored


def moved_binders(old, new, baseline):
    """Reproduce tests/book-binder-scopes.tsv from the two built releases.

    Run python3 scripts/compare_api.py both ../v1.2.0 . --binder-scopes
    from the v1.3.0 checkout. Each entry records the original scopes in order.
    """
    for key in sorted(baseline.keys() & new.keys()):
        if literal_proof(key, old[key]) == literal_proof(key, new[key]):
            continue
        if stable_signature(key, old[key]) != stable_signature(key, new[key]):
            continue
        scopes = [f'{m["scope"]} {m["idx"]}' for m in MACRO_BINDER.finditer(old[key])]
        if scopes:
            yield "\t".join([key, *scopes])


def book_source(namespace):
    books = ("LeanOCO", "LeanOptML") if namespace == "both" else (namespace,)
    imports = "\n".join(f"import {book}" for book in books)
    condition = " || ".join(f"(`{book}).isPrefixOf name" for book in books)
    return """IMPORTS
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants do
    if (CONDITION) && !name.isInternal then
      let ty := (repr info.type).pretty 1000000 |>.replace "\\n" " "
      IO.println s!"API\\t{name}\\t{info.levelParams}\\t{ty}"
""".replace("IMPORTS", imports).replace("CONDITION", condition)


def inventory(root, namespace):
    source = (Path(__file__).with_name("ExerciseAPI.lean").read_text(encoding="utf-8")
              if namespace == "OCOSolutions" else book_source(namespace))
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
    parser.add_argument("book", choices=["LeanOCO", "LeanOptML", "both", "OCOSolutions"])
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--binder-scopes", action="store_true",
                        help="print moved book binder metadata from the earlier checkout")
    args = parser.parse_args()
    old, new = (inventory(repo, args.book) for repo in (args.before, args.after))
    if args.binder_scopes:
        if args.book != "both":
            parser.error("--binder-scopes requires both book imports")
        path = Path(__file__).resolve().parents[1] / "tests" / "baseline.tsv"
        baseline = dict(row.split("\t") for row in path.read_text(encoding="utf-8").splitlines())
        if any(k not in old or hashlib.sha256(old[k].encode()).hexdigest() != digest
               for k, digest in baseline.items()):
            raise SystemExit("Source checkout differs from the original book interface")
        for row in moved_binders(old, new, baseline):
            print(row)
        return
    removed = old.keys() - new.keys()
    added = new.keys() - old.keys()
    changed = {k for k in old.keys() & new.keys() if old[k] != new[k] and
               (args.book == "OCOSolutions" or stable_signature(k, old[k]) != stable_signature(k, new[k]))}
    for kind, names in [("removed", removed), ("changed", changed), ("added", added)]:
        for name in sorted(names):
            print(kind, name)
    print(f"{args.book}: {len(old)} baseline declarations, {len(removed)} removed, "
          f"{len(changed)} changed, {len(added)} additions")
    if removed or changed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

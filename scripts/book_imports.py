"""Collect the Mathlib modules needed by the unified build and its tests."""
from pathlib import Path

from audit_sources import IMPORT, code


def imports(path):
    return set(IMPORT.findall(code(path.read_text(encoding="utf-8"))))


def resolve(roots, tests):
    direct = {name for path in tests for name in imports(path)
              if name.split(".")[0] in roots}
    if not direct:
        raise ValueError("no book imports in tests")
    todo, seen, mathlib = list(direct), set(), set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        prefix = name.split(".")[0]
        if prefix in roots:
            path = roots[prefix] / (name.replace(".", "/") + ".lean")
            todo.extend(imports(path) - seen)
        elif prefix == "Mathlib":
            mathlib.add(name)
        elif prefix not in {"Lean", "Std", "Init", "Batteries", "Qq", "Aesop"}:
            raise ValueError(f"unresolved package in book tests: {name}")
    return sorted(direct), sorted(mathlib)


if __name__ == "__main__":
    roots = {name: Path(".") for name in
             ("LeanRegret", "LeanOptimization", "LeanOCO", "LeanOptML", "LeanControl", "OCOSolutions", "OptMLSolutions", "ControlSolutions")}
    roots["Lemmata"] = Path(".lake/packages/lemmata/lean")
    tests = [Path("LeanRegret/All.lean"), Path("Audit.lean"),
             *Path("tests").glob("*.lean"), *Path("examples").glob("*.lean")]
    _, modules = resolve(roots, tests)
    if not modules:
        raise SystemExit("No Mathlib modules resolved")
    print(*modules, sep="\n")

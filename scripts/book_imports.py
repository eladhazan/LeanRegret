"""Resolve the book modules exercised by the tests and their Mathlib roots."""
import sys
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
    oco, ml, lemmata, *tests = map(Path, sys.argv[1:])
    targets, modules = resolve({"LeanOCO": oco, "LeanOptML": ml, "Lemmata": lemmata}, tests)
    print(*targets, *modules, sep="\n")

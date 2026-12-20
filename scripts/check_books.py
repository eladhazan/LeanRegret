"""Check both book APIs, OCO exercises and tracked PDF targets against local baselines."""
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re

from compare_api import inventory


def signatures(directory):
    # Use the exact compiler from lean-toolchain for both sides of this comparison.
    return {name: hashlib.sha256(signature.encode()).hexdigest()
            for name, signature in inventory(directory, "both").items()}


def check_api():
    expected = dict(csv.reader(Path("tests/baseline.tsv").read_text().splitlines(), delimiter="\t"))
    if len(expected) != 2662:
        raise SystemExit("Incomplete original book interface")
    now = signatures(Path("."))
    changed = sorted(k for k, v in expected.items() if now.get(k) != v)
    if changed:
        raise SystemExit(f"Missing or changed declarations: {changed}")
    print(f"Checked {len(expected)} public types and universe lists, {len(now)-len(expected)} additions.")


def exercise_signatures(directory):
    # Keep the exercise numbers and declaration kind readable. The digest covers
    # the universes, type and (for definitions only) body emitted by Lean.
    result = {}
    for name, entry in inventory(directory, "OCOSolutions").items():
        ids, kind, signature = entry.split("\t", 2)
        result[name] = (ids, kind, hashlib.sha256(signature.encode()).hexdigest())
    return result


def check_exercises():
    with Path("tests/exercise-baseline.tsv").open(encoding="utf-8") as stream:
        expected = {name: (ids, kind, digest)
                    for name, ids, kind, digest in csv.reader(stream, delimiter="\t")}
    counts = Counter((ids != "-", kind) for ids, kind, _ in expected.values())
    if counts != {(True, "theorem"): 246, (True, "def"): 2, (False, "def"): 313}:
        raise SystemExit("Incomplete v1.1.0 exercise baseline")
    now = exercise_signatures(Path("."))
    changed = sorted(k for k, v in expected.items() if now.get(k) != v)
    if changed:
        raise SystemExit(f"Missing or changed exercise references, types or definitions: {changed}")
    print("Checked 248 indexed exercise declarations and 313 supporting definitions.")


def check_map():
    # The mapping records source positions for the original editions. Fail if
    # an edit shifts any target, including moving a declaration to another file.
    counts = {"OCO": 0, "OptML": 0}
    with Path("docs/proof-links/proofs.tsv").open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            counts[row["book"]] += 1
            path, anchor = row["target"].split("#L")
            start, *end = map(int, anchor.split("-L"))
            lines = Path(path).read_text(encoding="utf-8").splitlines()
            if not (1 <= start <= (end[0] if end else start) <= len(lines)):
                raise SystemExit(f"Out of range: {row['target']}")
            decl = r"\b" + re.escape(row["kind"]) + r"\s+" + re.escape(row["declaration"])
            if not re.search(decl + r"(?=\s|$|[:({\[])", lines[start-1]):
                raise SystemExit(f"Moved declaration: {row['target']} {row['declaration']}")
    if counts != {"OCO": 197, "OptML": 68}:
        raise SystemExit(f"Missing PDF targets: {counts}")
    print(f"Checked local PDF destinations: {counts}")


if __name__ == "__main__":
    check_map()
    check_api()
    check_exercises()

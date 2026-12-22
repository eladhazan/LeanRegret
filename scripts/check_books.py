"""Check both book APIs, OCO exercises and tracked PDF targets against local baselines."""
from collections import Counter
import csv
import hashlib
from pathlib import Path
import re

from audit_sources import code
from compare_api import historical_signature, inventory
from functools import cache
import argparse


def signatures(directory):
    # Keep the original digest authoritative, even for moved structures.
    scope_path = Path(__file__).resolve().parents[1] / "tests" / "book-binder-scopes.tsv"
    scopes = {}
    for row in scope_path.read_text(encoding="utf-8").splitlines():
        key, *names = row.split("\t")
        if key in scopes or not names:
            raise SystemExit(f"Invalid binder record for {key}")
        scopes[key] = names
    result = {}
    for name, signature in inventory(directory, "both").items():
        signature = historical_signature(name, signature, scopes.get(name))
        result[name] = hashlib.sha256(signature.encode()).hexdigest()
    return result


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
    # A migrated definition must match both the archived and reviewed digests.
    # FirstOrderCompatibility and AdaptiveCompatibility prove the old formulae
    # by reduction. Also check the new core definitions behind those aliases.
    moved = added = 0
    with Path("tests/shared-definitions.tsv").open(encoding="utf-8") as stream:
        for name, old, current in csv.reader(stream, delimiter="\t"):
            before = None if old == "-" else ("-", "def", old)
            if expected.get(name) != before:
                raise SystemExit(f"Invalid exercise migration: {name}")
            moved += before is not None
            added += before is None
            expected[name] = ("-", "def", current)
    if (moved, added) != (9, 12):
        raise SystemExit("Incomplete definition migration")
    now = exercise_signatures(Path("."))
    changed = sorted(k for k, v in expected.items() if now.get(k) != v)
    if changed:
        raise SystemExit(f"Missing or changed exercise references, types or definitions: {changed}")
    print("Checked 248 indexed exercise declarations and 313 original and 12 additional supporting definitions.")


@cache
def source(path):
    return code(path.read_text(encoding="utf-8")).splitlines()


def check_map(archive=None):
    """Track each published declaration independently of edits above it.

    Only compare physical lines in a checkout of the edition they belong to.
    The historical TSV is immutable. Current links are tested by check_links.py.
    """
    counts = {"OCO": 0, "OptML": 0}
    with Path("docs/proof-links/proofs.tsv").open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            counts[row["book"]] += 1
            path, anchor = row["target"].split("#L")
            lines = source((archive or Path(".")) / path)
            kind = re.escape(row["kind"])
            name = re.escape(row["declaration"])
            decl = re.compile(
                r"^\s*(?:@\[.*?\]\s*)*(?:(?:private|public|protected|noncomputable) +)*"
                + kind + r"\s+" + name + r"(?=\s|$|[:({\[])")
            matches = [i for i, line in enumerate(lines, 1) if decl.match(line)]
            if len(matches) != 1:
                raise SystemExit(f"Expected one {row['declaration']} in {path}, found {matches}")
            if archive:
                start, *end = map(int, anchor.split("-L"))
                if start != matches[0] or not start <= (end or [start])[0] <= len(lines):
                    raise SystemExit(f"Incorrect historical anchor: {row['target']}")
    if counts != {"OCO": 197, "OptML": 68}:
        raise SystemExit(f"Missing PDF targets: {counts}")
    print(f"Checked {'historical anchors' if archive else 'published declarations'}: {counts}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, help="check exact line ranges in a v1.0.0 source tree")
    args = parser.parse_args()
    check_map(args.archive)
    if args.archive is None:
        check_api()
        check_exercises()

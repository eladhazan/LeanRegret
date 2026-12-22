"""Check both book APIs, OCO exercises and tracked PDF targets against local baselines."""
import argparse
from collections import Counter
import csv
from functools import cache
import hashlib
import json
from pathlib import Path
import re

from audit_sources import code
from compare_api import historical_signature, inventory


# These two pins are the only pair using the original compiler's scope repairs.
ORIGINAL = ("v4.35.0", "56a005855ea17e0b0958f73ec801ae140b0a1679")


def pins(root):
    lean = (root / "lean-toolchain").read_text().strip().removeprefix("leanprover/lean4:")
    manifest = json.loads((root / "lake-manifest.json").read_text())
    mathlib, = (p.get("rev", "") for p in manifest["packages"] if p["name"] == "mathlib")
    if not re.fullmatch(r"v[0-9][a-zA-Z0-9.+-]*", lean) or not re.fullmatch("[0-9a-f]{40}", mathlib):
        raise SystemExit("Expected a pinned Lean release and a full Mathlib revision")
    return lean, mathlib


def differences(group, expected, actual):
    """Only the final digest may vary. Names, exercise IDs and kinds stay fixed."""
    changed = []
    for name, entry in sorted(expected.items()):
        if name not in actual or actual[name][:-1] != entry[:-1]:
            raise SystemExit(f"Missing or reclassified {group} declaration: {name}")
        if actual[name][-1] != entry[-1]:
            changed.append((group, name, entry[-1], actual[name][-1]))
    return changed


def check_changes(pair, changes, propose=False, *, root=Path(".")):
    # Each toolchain gets an independent delta against the same published records.
    # Exact comparison rejects stale, duplicated, unrelated or missing rows.
    if pair == ORIGINAL:
        if propose:
            raise SystemExit("The original toolchain uses the published baselines")
        if changes:
            raise SystemExit(f"Changed signatures: {[name for _, name, *_ in changes]}")
        return
    name = f"lean-{pair[0]}-mathlib-{pair[1]}.tsv"
    reviewed = root / "tests/baselines" / name
    content = f"# lean={pair[0]} mathlib={pair[1]}\n" + "".join("\t".join(row) + "\n" for row in changes)
    if propose:
        proposal = root / "build" / name
        proposal.parent.mkdir(exist_ok=True)
        with proposal.open("x", encoding="utf-8") as out:
            out.write(content)
        print(f"Review {proposal} against the kernel comparison before adding {reviewed}.")
    elif not reviewed.is_file() or reviewed.read_text(encoding="utf-8") != content:
        raise SystemExit(f"Missing or stale {reviewed}. See the upgrade procedure in CONTRIBUTING.md.")
    else:
        print(f"Checked {len(changes)} reviewed digest changes in {reviewed}.")


def original_scopes():
    scope_path = Path(__file__).resolve().parents[1] / "tests" / "book-binder-scopes.tsv"
    scopes = {}
    for row in scope_path.read_text(encoding="utf-8").splitlines():
        key, *names = row.split("\t")
        if key in scopes or not names:
            raise SystemExit(f"Invalid binder record for {key}")
        scopes[key] = names
    return scopes


def signatures(directory, original):
    scopes = original_scopes() if original else {}
    result = {}
    for name, signature in inventory(directory, "both").items():
        if original:
            signature = historical_signature(name, signature, scopes.get(name))
        result[name] = (hashlib.sha256(signature.encode()).hexdigest(),)
    return result


def book_changes(original):
    with Path("tests/baseline.tsv").open(encoding="utf-8") as stream:
        expected = {name: (digest,) for name, digest in csv.reader(stream, delimiter="\t")}
    if len(expected) != 2662:
        raise SystemExit("Incomplete original book interface")
    now = signatures(Path("."), original)
    changes = differences("book", expected, now)
    print(f"Compared {len(expected)} public types and universe lists, {len(now)-len(expected)} additions.")
    return changes


def exercise_signatures(directory):
    # Keep the exercise numbers and declaration kind readable. The digest covers
    # the universes, type and (for definitions only) body emitted by Lean.
    result = {}
    for name, entry in inventory(directory, "OCOSolutions").items():
        ids, kind, signature = entry.split("\t", 2)
        result[name] = (ids, kind, hashlib.sha256(signature.encode()).hexdigest())
    return result


def exercise_changes():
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
    changes = differences("exercise", expected, now)
    print("Compared 248 indexed exercise declarations and 313 original and 12 additional supporting definitions.")
    return changes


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
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--propose-baseline", action="store_true",
                        help="write a candidate toolchain delta under build/ for manual review")
    action.add_argument("--archive", type=Path, help="check exact line ranges in a v1.0.0 source tree")
    args = parser.parse_args()
    check_map(args.archive)
    if args.archive is None:
        pair = pins(Path("."))
        check_changes(pair, book_changes(pair == ORIGINAL) + exercise_changes(), args.propose_baseline)

"""Check the two book APIs and tracked PDF targets without fetching the old repositories."""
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

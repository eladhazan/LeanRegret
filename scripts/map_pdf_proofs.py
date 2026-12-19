#!/usr/bin/env python3
"""Check printed proof links against their original declarations and a unified checkout.

Requires PyMuPDF. Reads both PDFs and two baseline Git checkouts from disk.
Prints one TSV row per PDF link annotation. No writes or network access.
Targets are repository-relative until a permanent revision is chosen.
"""
import argparse
import csv
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import sys

import fitz

# The older OCO commit used by the PDF and the newer one used for the
# API audit have identical trees (GitHub compare, no files changed).
OCO_PRINT = "3257624db0554b14fa2daf6b4a39f5b76b5b0708"
OCO_AUDIT = "47fa365237039ab40067498dd7e553219a6cb71f"
ML_PRINT = "88bf80d32d344e49b7076d846c4a4b2f2a22b6e6"
BASE = {"LeanOCO": OCO_AUDIT, "LeanOptML": ML_PRINT}
PINS = {"OCO": {"LeanOCO": OCO_PRINT},
        "OptML": {"LeanOCO": OCO_AUDIT, "LeanOptML": ML_PRINT}}
EXPECTED = {"OCO": 197, "OptML": 68}
LINK = re.compile(
    r"https://github\.com/eladhazan/(?P<repo>LeanOCO|LeanOptML)/blob/(?P<sha>[a-f0-9]{40})/"
    r"(?P<path>(?P=repo)/(?:[\w-]+/)*[\w-]+\.lean)#L(?P<start>[1-9]\d*)(?:-L(?P<end>[1-9]\d*))?"
)
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*"
    r"(theorem|def|lemma|structure|class|instance|abbrev|inductive|opaque)\s+([^\s:({\[]+)"
)


def index(text):
    lines = text.splitlines()
    labels = defaultdict(list)
    names = {}
    for i, line in enumerate(lines, 1):
        found = DECL.match(line)
        if found:
            names[i] = found.groups()
            labels[found.groups()].append(i)
    return lines, labels, names


@lru_cache(None)
def sources(originals, target, repo, path):
    data = subprocess.check_output(
        ["git", "-C", str(originals / repo), "show", f"{BASE[repo]}:{path}"]
    ).decode("utf-8")
    return index(data), index((target / path).read_text(encoding="utf-8"))


def resolve(args, book, url):
    m = LINK.fullmatch(url)
    if not m or PINS[book].get(m["repo"]) != m["sha"]:
        raise ValueError(f"Unexpected link or source pin in {book}: {url}")
    path, line = m["path"], int(m["start"])
    (old, before, names), (new, after, _) = sources(args.originals, args.target, m["repo"], path)
    key = names.get(line)
    if key is None or len(before[key]) != 1 or len(after[key]) != 1:
        raise ValueError(f"Missing or ambiguous declaration at {url}: {key}")
    dest = after[key][0]
    anchor = f"{path}#L{dest}"
    if m["end"]:
        end = int(m["end"])
        last = dest + end - line
        if not line <= end <= len(old) or old[line - 1:end] != new[dest - 1:last]:
            raise ValueError(f"Explicit source range changed. Inspect {url}")
        anchor += f"-L{last}"
    return (*key, anchor, dest != line, bool(m["end"]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--oco-pdf", required=True, type=Path)
    p.add_argument("--optml-pdf", required=True, type=Path)
    p.add_argument("--originals", required=True, type=Path,
                   help="Parent of the LeanOCO and LeanOptML baseline Git checkouts")
    p.add_argument("--target", type=Path, default=Path.cwd(), help="Unified checkout")
    args = p.parse_args()
    records = []
    for book, file in [("OCO", args.oco_pdf), ("OptML", args.optml_pdf)]:
        counts = Counter()
        urls = {}
        with fitz.open(file) as pdf:
            for page in pdf:
                for link in page.get_links():
                    url = link.get("uri", "")
                    if ".lean" not in url:
                        continue
                    kind, name, anchor, moved, span = resolve(args, book, url)
                    counts["links"] += 1
                    counts["moved"] += moved
                    counts["ranges"] += span
                    urls[url] = moved
                    records.append((book, page.number + 1, kind, name, url, anchor))
        if counts["links"] != EXPECTED[book]:
            raise ValueError(f"Unexpected PDF edition or missing links in {file}: {counts}")
        print(f'{book}: {counts["links"]} links, {counts["moved"]} moved, '
              f'{counts["ranges"]} exact ranges, {len(urls)} unique links '
              f'({sum(urls.values())} moved)', file=sys.stderr)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("book", "pdf_page", "kind", "declaration", "original", "target"))
    writer.writerows(records)


if __name__ == "__main__":
    main()

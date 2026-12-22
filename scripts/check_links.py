#!/usr/bin/env python3
"""Offline check of the book and exercise proof indexes and their local Markdown notes."""

from functools import cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX_ROWS = {"LeanOCO": 147, "LeanOptML": 68, "OCOSolutions": 79, "OptMLSolutions": 28}
LINK = re.compile(r"\[([^\]]*)\]\(([^)]+)\)")
DECL = re.compile(r"(?:noncomputable )?(?:def|theorem|lemma|structure|abbrev|class|alias) (\S+)")


@cache
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


@cache
def headings(path):
    # The book notes use simple, unformatted headings for internal links.
    return {
        re.sub(r"[^\w -]", "", line.lstrip("# ").lower()).replace(" ", "-")
        for line in lines(path) if line.startswith("#")
    }


def check(source, url, label, verify_name):
    filename, _, anchor = url.partition("#")
    target = (source.parent / filename).resolve() if filename else source
    if not target.is_relative_to(ROOT) or not target.exists():
        return "missing or nonlocal target"
    if not anchor:
        return
    if target.suffix == ".md":
        if anchor not in headings(target):
            return "missing heading"
        return
    if target.suffix != ".lean" or not re.fullmatch(r"L[1-9][0-9]*", anchor):
        return "unexpected anchor"
    number = int(anchor[1:])
    content = lines(target)
    decl = DECL.match(content[number - 1]) if number <= len(content) else None
    if not decl:
        return "expected a Lean declaration"
    # OCO uses code spans for declaration names. OptML escapes underscores.
    if verify_name or (label.startswith("`") and label.endswith("`")):
        name = label.strip("`").replace(r"\_", "_")
        actual = decl.group(1)
        if actual != name and not name.endswith("." + actual) and not actual.endswith("." + name):
            return f"expected {name}, found {actual}"


def main():
    failures = []
    links = anchors = 0
    for book, expected in INDEX_ROWS.items():
        rows = set()
        for source in sorted((ROOT / "docs" / book).glob("*.md")):
            for n, line in enumerate(lines(source), 1):
                index = "README.md" if book.endswith("Solutions") else "Book.md"
                row = source.name == index and line.startswith("|") and ".lean#L" in line
                where = f"{source.relative_to(ROOT)}:{n}"
                if row:
                    item = line.split("|")[1].strip()
                    if item in rows:
                        failures.append(f"{where}: duplicate entry {item}")
                    rows.add(item)
                for label, url in LINK.findall(line):
                    if url.startswith(("https://", "http://")):
                        if re.match(r"https?://github.com/eladhazan/Lean\w+/blob/", url):
                            failures.append(f"{where}: use a local proof link for {url}")
                        continue
                    links += 1
                    anchors += ".lean#L" in url
                    error = check(source, url, label, row and book != "LeanOCO")
                    if error:
                        failures.append(f"{where}: {error} in {url}")
        if len(rows) != expected:
            failures.append(f"{book}: expected {expected} index entries, found {len(rows)}")
    # The Control indexes span chapters and the appendix in two files.
    # The remaining pages also have hand-maintained links to Lean code.
    control = 0
    for source in (ROOT / "docs/OnlineControl.md", ROOT / "docs/OnlineControlFoundations.md",
                   ROOT / "README.md", ROOT / "docs/Verification.md", ROOT / "docs/proof-links/README.md"):
        for n, line in enumerate(lines(source), 1):
            for label, url in LINK.findall(line):
                if ".lean#L" not in url or url.startswith(("https://", "http://")):
                    continue
                is_control = source.name.startswith("OnlineControl")
                links += 1
                anchors += 1
                control += is_control
                error = check(source, url, label, is_control)
                if error:
                    failures.append(f"{source.relative_to(ROOT)}:{n}: {error} in {url}")
    if control != 229:
        failures.append(f"Expected 229 Control references, found {control}")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"Checked {sum(INDEX_ROWS.values())} OCO/OptML entries, {control} Control references and {links} local links "
          f"including {anchors} Lean declaration anchors.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Reproduce the two-book source inventory. Read-only, Python 3.10+, no dependencies."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re

OCO, ML = "LeanOCO", "LeanOptML"
IMPORT = re.compile(r"^[ \t]*(?:(?:public|private|meta) +)*import +([\w.]+)", re.M)
DECL = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\] *)*(?:(?:private|public|protected|noncomputable|unsafe) +)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\b", re.M
)
FLAG = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|axioms|native_decide|unsafe|implemented_by|extern)\b")
COMMENT = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
NESTED = re.compile(r"/-|-/")


def code(text):
    """Mask nested Lean comments, line comments and ordinary strings, preserving lines."""
    parts, start, depth = [], 0, 0
    while match := (NESTED if depth else COMMENT).search(text, start):
        if not depth:
            parts.append(text[start:match.start()])
        left = start if depth else match.start()
        parts.append(" " + "\n" * text.count("\n", left, match.end()))
        depth += (match[0] == "/-") - (match[0] == "-/")
        start = match.end()
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(parts) + text[start:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("oco", type=Path)
    parser.add_argument("optml", type=Path)
    parser.add_argument("--modules", action="store_true", help="include each module and its direct imports")
    args = parser.parse_args()
    roots = {OCO: args.oco, ML: args.optml}
    graph, decls, digests, flags = {}, {}, {}, []

    def closure(root):
        seen, queue = set(), [root]
        while queue:
            mod = queue.pop()
            if mod in seen:
                continue
            seen.add(mod)
            if mod not in graph:
                owner = mod.split(".")[0]
                path = roots[owner] / (mod.replace(".", "/") + ".lean")
                text = path.read_text(encoding="utf-8").rstrip()
                digests[mod] = hashlib.sha256(text.encode()).hexdigest()
                src = code(text)
                graph[mod] = set(IMPORT.findall(src))
                decls[mod] = Counter(DECL.findall(src))
                for m in FLAG.finditer(src):
                    flags.append((mod, src.count("\n", 0, m.start()) + 1, m[0]))
            queue.extend(dep for dep in graph[mod] if dep.split(".")[0] in roots)
        return seen

    oco, ml = closure(OCO), closure(ML)
    report = {}
    for root in roots:
        modules = sorted(m for m in graph if m.split(".")[0] == root)
        total = sum((decls[m] for m in modules), Counter())
        manifest = "".join(f"{m} {digests[m]}\n" for m in modules)
        report[root] = {
            "source_manifest_sha256": hashlib.sha256(manifest.encode()).hexdigest(),
            "modules": len(modules),
            "declarations": total,
        }

    direct = {m: sorted(d for d in graph[m] if d.split(".")[0] == OCO)
              for m in ml if m.split(".")[0] == ML}
    direct = {m: ds for m, ds in direct.items() if ds}
    index = (args.optml / "docs" / "Book.md").read_text(encoding="utf-8")
    rows = re.findall(r"^\|.*\| (LeanOCO|LeanOptML) \| *$", index, re.M)
    report["reuse"] = {
        "shared_modules": len(oco & ml),
        "oco_only_via_optml": sorted(m for m in ml - oco if m.split(".")[0] == OCO),
        "sources": len(direct),
        "targets": len({d for ds in direct.values() for d in ds}),
        "edges": sum(map(len, direct.values())),
        "imports": direct,
        "optml_index": Counter(rows),
    }
    report["review_markers"] = sorted(flags)
    if args.modules:
        report["modules"] = {
            m: {"imports": sorted(graph[m]), "declarations": decls[m]} for m in graph
        }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

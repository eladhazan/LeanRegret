"""Build the exercise-to-theorem index and check that the guide stays in sync."""
from argparse import ArgumentParser
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs/OptMLSolutions"
INDEX = DOCS / "README.md"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def shared_theorems():
    """Find proofs behind aliases and named applications in the current checkout."""
    base = ROOT
    found = {}
    families = ("LeanOptimization", "LeanOCO", "OCOSolutions")
    for src in sorted(src for family in families for src in (base / family).rglob("*.lean")):
        text = src.read_text(encoding="utf-8")
        stack = []
        for num, line in enumerate(text.splitlines(), 1):
            if space := re.fullmatch(r"namespace ([.\w]+)", line):
                stack.append(space[1])
            elif stack and line == "end " + stack[-1]:
                stack.pop()
            namespace = ".".join(stack)
            m = re.match(r"^(?:theorem|lemma)\s+(\w+)", line)
            if m:
                found[namespace + "." + m[1]] = (
                    "../../"
                    f"{src.relative_to(base).as_posix()}#L{num}")
    return found


def sources():
    shared = shared_theorems()
    found = {}
    imports = set(re.findall(r"^public import OptMLSolutions\.(\w+)$",
                             (ROOT / "OptMLSolutions.lean").read_text(), re.M))
    modules = sorted((ROOT / "OptMLSolutions").glob("*.lean"))
    require(imports == {src.stem for src in modules}, "Update the root module imports")
    for src in modules:
        text = src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text),
                f"Inspect proof source {src.name} for unchecked dependencies")
        namespaces = re.findall(r"^namespace OptMLSolutions\.(\w+)$", text, re.M)
        require(len(namespaces) == 1, f"Expected one exercise namespace in {src.name}")
        # Keep a local signature when its statement uses an OptML definition.
        # The proof of such a theorem is a single application of an OCO result.
        wrappers = dict(re.findall(
            r"^theorem (\w+)\b[^\n]*(?:\n    [^\n]*)*?:=\n  (OCOSolutions[.\w]+)\b",
            text, re.M))
        for number, line in enumerate(text.splitlines(), 1):
            match = re.match(r"^(?:theorem|lemma|alias)\s+(\w+)", line)
            if match:
                key = namespaces[0] + "." + match[1]
                require(key not in found, f"Duplicate theorem {key}")
                local = f"../../{src.relative_to(ROOT).as_posix()}#L{number}"
                alias = re.match(r"^alias \w+ := ([.\w]+)$", line)
                target = alias[1] if alias else wrappers.get(match[1])
                if target:
                    require(target in shared, f"Missing shared proof for {target}")
                    found[key] = shared[target]
                else:
                    found[key] = local
    return found


def render():
    entries = sources()
    pages = [line.split("\t") for line in (DOCS / "pages.tsv").read_text().splitlines()]
    rows = [line.split("\t") for line in (DOCS / "exercises.tsv").read_text().splitlines()]
    require(len(rows) == len(pages) == len({r[0] for r in rows}) == 28, "Check exercise count")
    pdf = "https://www.ehazan.com/optml/solutions/OptML-Solutions.pdf"
    lines = ["# OptML exercise solutions", "",
             f"[Solutions (PDF)]({pdf}) · [Book](../LeanOptML/Book.md) · [Shared results](../LeanOptML/Exercises.md)", "",
             "Use `import OptMLSolutions` for the 26 numbered exercises and the two in-text proofs (2.A and 3.A). "
             "Select a number for the written solution or a theorem for its exact hypotheses. "
             "Shared results link directly to the underlying proofs. For 9.4, Lean checks the mathematics and the PDF reports the experimental results.", ""]
    seen = set()
    chapter = None
    for i, ((key, title, page), (number, status, names, scope)) in enumerate(zip(pages, rows)):
        require(key == number and int(page) > 0, f"Check page map for {key}")
        require(status == ("Experiment" if key == "9.4" else "Proved"), f"Check status for {key}")
        if chapter != key.split(".")[0]:
            chapter = key.split(".")[0]
            lines += [f"## Chapter {chapter}", "", "| Exercise | Scope and proof links |", "|---|---|"]
        links = []
        for ref in names.split():
            seen.add(ref)
            url = entries[ref]
            path, n = url.split("#L")
            decl = (DOCS / path).read_text().splitlines()[int(n) - 1]
            links.append(f"[{decl.split()[1]}]({url})")
        scope = scope.replace("|", "&#124;")
        lines.append(f'| <a name="ex-{key}"></a>[{key}]({pdf}#page={page}) {title} | {scope}<br>{" · ".join(links)} |')
        if key == pages[-1][0] or pages[i + 1][0].split(".")[0] != chapter:
            lines.append("")
    require(seen == entries.keys(), "Check coverage of exercise theorems")
    print(f"{len(rows)} solutions, {len(seen)} distinct indexed theorems")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    if parser.parse_args().check:
        require(INDEX.read_text() == render(), "Run python3 scripts/optml_exercises.py")
    else:
        INDEX.write_text(render())

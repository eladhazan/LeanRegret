"""Build the OCO exercise index with direct links into the guide and Lean sources."""
from pathlib import Path
from collections import Counter
import re
import sys

from optml_exercises import shared_theorems

root = Path(__file__).resolve().parents[1]
docs = root / 'docs' / 'OCOSolutions'
guide = 'https://www.ehazan.com/oco/solutions'
rows = [row.split('\t') for row in (docs / 'exercises.tsv').read_text().splitlines()]
sizes = [3, 8, 4, 6, 11, 6, 5, 5, 7, 8, 4, 4, 4, 4]
ids = [f'{ch}.{ex}' for ch, n in enumerate(sizes, 1) for ex in range(1, n+1)]
if [r[0] for r in rows] != ids or any(len(r) != 6 for r in rows):
    raise ValueError(f'The exercise index must cover all {len(ids)} exercises in order')
pages = [int(r[5]) for r in rows]
if min(pages) < 1 or sorted(pages) != pages or any(not r[4] for r in rows):
    raise ValueError('Missing exercise title or invalid guide page')
labs = {r[0] for r in rows if r[1] == 'Experiment'}
if labs != {'3.4', '4.4', '7.5', '10.8', '11.2'}:
    raise ValueError("Unexpected experiment list")
counts = Counter(r[1] for r in rows)
if counts.keys() - {'Proved', 'Experiment'}:
    raise ValueError(counts)
locations = {}
shared = shared_theorems()
for p in sorted((root / 'OCOSolutions').glob('*.lean')):
    # A Lean namespace may span several source files (for example Geometry).
    source = p.read_text()
    namespaces = set(re.findall(r'^namespace OCOSolutions\.([\w.]+)$', source, re.M))
    if len(namespaces) != 1:
        raise ValueError(f'Expected one exercise namespace in {p.name}')
    namespace, = namespaces
    for n, line in enumerate(source.splitlines(), 1):
        m = re.match(r'^(?:theorem|lemma|alias|def|noncomputable def)\s+([^\s:(]+)', line)
        if m:
            decl = namespace + '.' + m[1]
            if decl in locations:
                raise ValueError(f'Ambiguous declaration {decl}')
            # Follow same-name aliases to the proof. A renamed result opens at its alias.
            alias = re.fullmatch(r'alias (\w+) := (LeanOCO\.[.\w]+\.\1)', line)
            locations[decl] = shared[alias[2]] if alias else f'../../{p.relative_to(root)}#L{n}'
report = [
    '# OCO exercise solutions', '',
    f"**{len(rows)} exercises · {counts['Proved']} mathematical proofs · {counts['Experiment']} experiments**", '',
    f'[Solutions (PDF)]({guide}/OCO-Solutions.pdf) · [Book](https://www.ehazan.com/oco/OCO-v3.0.pdf)', '',
    'Select an exercise number to read the solution or a declaration to see its exact hypotheses in Lean. '
    'Use `import OCOSolutions` for the full collection. The book proofs remain available through `import LeanOCO`.', '',
    'A **proved** entry covers the mathematical result in the model described below. '
    'The argument, hypotheses or constants can differ from the prose. For example, 11.4 uses a finite population. '
    'For an **experiment**, Lean checks the listed mathematics and the PDF reports the empirical results.', '',
    ' · '.join(f'[Chapter {c}](#chapter-{c})' for c in range(1, len(sizes)+1)), '']
last = None
for key, state, names, note, title, page in rows:
    c, num = key.split('.')
    if c != last:
        report += [f'## Chapter {c}', '', '| Exercise | Status | Scope and proof links |', '|---|---|---|']
        last = c
    links = []
    for name in names.split():
        if name not in locations:
            raise ValueError(f'{key}: unknown declaration {name}')
        links.append(f'[{name.split(".")[-1]}]({locations[name]})')
    if not links:
        raise ValueError(f'No declaration for {key}')
    report += [f'| [{key}]({guide}/OCO-Solutions.pdf#page={page}) {title} | {state} | {note.replace("|", "&#124;")}<br>{" · ".join(links)} |']
    if int(num) == sizes[int(c)-1]:
        report.append('')
target = docs / 'README.md'
content = '\n'.join(report)
if '--check' in sys.argv:
    if not target.exists() or target.read_text() != content:
        raise ValueError('Regenerate the proof index with python3 scripts/oco_exercises.py')
else:
    target.write_text(content)
print(report[2].strip('*'))

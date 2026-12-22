# Matching the book PDFs to the merged Lean sources

The original 13-chapter OCO 3.0 and OptML 1.0 PDFs link to the [LeanRegret v1.0.0 source](https://github.com/eladhazan/LeanRegret/tree/e6463ff5932a7c42832d342bf65a8833d6583802).
Their 265 proof links use the full commit ID so later edits cannot move the lines a reader sees.

The expanded OCO book includes [Chapter 14](../LeanOCO/OracleRegret.md).
The [book index](../LeanOCO/Book.md#chapter-14) lists the four new results and
Algorithm 40. The link checker validates the declaration names and lines.

The [TSV](proofs.tsv) records the original, pre-migration PDFs. It maps each Lean link annotation
in those editions to the corresponding declaration in the current checkout.
Its page numbers count physical PDF pages from 1. Multiple annotations may share a destination.

| Book | Annotations | Changed line numbers | Distinct URLs | Distinct URLs with shifted lines |
|---|---:|---:|---:|---:|
| OCO v3.0 | 197 | 52 | 169 | 42 |
| OptML v1.0 | 68 | 32 | 65 | 32 |

The rebuilt PDFs follow the [original mapping](https://github.com/eladhazan/LeanRegret/blob/af14359d87ad36057126c04cc75591bba935b433/docs/proof-links/proofs.tsv) with one intentional change. On OCO PDF page 146,
[Theorem 7.1](../../LeanOCO/Chapter07/Offline.lean#L58) links to `conditionalGradient_rate_on`,
which requires the model inequalities only on the feasible set. The original link maps to
the [calculus variant](../../LeanOCO/Chapter07/Offline.lean#L76) with global hypotheses.

## Reproducing the historical comparison

At v1.0.0 the six OCO ranges selected identical lines of code after moving.
The live target for Proposition 5.16 now spans three shorter proofs in
[FullOpt.lean](../../LeanOCO/Chapter05/FullOpt.lean#L73). The original URLs are unchanged.
The regular check requires a unique declaration of the same kind and name within the same source path.
Line ranges in this table refer to the archived edition. To check the original positions, run
`python3 scripts/check_books.py --archive /path/to/v1.0.0-checkout` from the current repository.
The current indexes keep their own line-accurate link checks.
It does not check the interpretation of a theorem in the surrounding prose or the availability of future URLs.

To reproduce the historical TSV against v1.0.0, use the pre-migration PDFs and install PyMuPDF. Put Git checkouts containing the two baseline revisions in a common directory.
The checker reads commits directly from Git objects and does not change either checkout.
The [OCO PDF and audit revisions have identical contents](https://github.com/eladhazan/LeanOCO/compare/3257624db0554b14fa2daf6b4a39f5b76b5b0708...47fa365237039ab40067498dd7e553219a6cb71f).
The audited baselines are LeanOCO at 47fa365 and LeanOptML at 88bf80d.

```sh
python3 scripts/map_pdf_proofs.py --oco-pdf OCO-v3.0-main.pdf --optml-pdf OptML-Book.pdf \
  --originals /path/to/baseline-checkouts --target /path/to/v1.0.0-checkout > historical.tsv
```

For a future edition, regenerate this list against a clean, frozen checkout and prepend the permanent GitHub blob URL ending with that new revision and a slash to each target.
Keep the existing repositories accessible for earlier PDFs.

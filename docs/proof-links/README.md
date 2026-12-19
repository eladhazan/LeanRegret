# Matching the book PDFs to the merged Lean sources

The two current PDFs still point to specific commits in LeanOCO and LeanOptML.
The TSV maps every Lean link annotation to a repository-relative target in the merged source.
Its page numbers count physical PDF pages from 1. Multiple annotations may share a destination.

| Book | Annotations | Changed line numbers | Distinct URLs | Distinct URLs with shifted lines |
|---|---:|---:|---:|---:|
| OCO v3.0 | 197 | 50 | 169 | 41 |
| OptML v1.0 | 68 | 32 | 65 | 32 |

The six source ranges in OCO still select identical lines of code after moving.
The check requires a unique declaration of the same kind and name within the same source path.
It does not check the interpretation of a theorem in the surrounding prose or the availability of future URLs.

To regenerate, install PyMuPDF. Put Git checkouts containing the two baseline revisions in a common directory.
The checker reads commits directly from Git objects and does not change either checkout.
The [OCO PDF and audit revisions have identical contents](https://github.com/eladhazan/LeanOCO/compare/3257624db0554b14fa2daf6b4a39f5b76b5b0708...47fa365237039ab40067498dd7e553219a6cb71f).
The audited baselines are LeanOCO at 47fa365 and LeanOptML at 88bf80d.

```sh
python3 scripts/map_pdf_proofs.py --oco-pdf OCO-v3.0-main.pdf --optml-pdf OptML-Book.pdf \
  --originals /path/to/baseline-checkouts --target /path/to/merged-checkout > proofs.tsv
```

For a future edition, regenerate this list against a clean, frozen checkout and prepend the permanent GitHub blob URL ending with that new revision and a slash to each target.
Keep the existing repositories accessible for earlier PDFs.

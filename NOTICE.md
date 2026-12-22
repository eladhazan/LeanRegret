# Source history and terms

This checkout combines the original three projects by Elad Hazan and the
[OCO](docs/OCOSolutions/README.md), [OptML](docs/OptMLSolutions/README.md) and [Control](docs/ControlSolutions.md) exercise proofs.
It preserves the original Lean namespaces, authorship notices and source references.

| Material | Revision |
| --- | --- |
| Reusable proofs in `LeanOptimization` and their original tests | [LeanOptimization dbf283b](https://github.com/eladhazan/LeanRegret/tree/dbf283b0422975945f40652cb4cf6588193acbf7) |
| OCO book sources, proof index and notes | [LeanOCO 4598bb7](https://github.com/eladhazan/LeanOCO/tree/4598bb716ba9a4b5db69e0592c26bba2a15b6fb1) |
| OptML book sources, proof index and notes | [LeanOptML 0f34743](https://github.com/eladhazan/LeanOptML/tree/0f347437b2022ec4d3c23e1b729da3339b381ccc) |

## License

Copyright 2026 Elad Hazan

Elad Hazan licenses all of his Lean source code in this repository under the
[Apache License, Version 2.0](LICENSE) (SPDX identifier `Apache-2.0`).
This includes the shared library, the three textbook formalizations (`LeanOCO`,
`LeanOptML` and [Online Control](docs/OnlineControl.md)), the `OCOSolutions`, `OptMLSolutions` and `ControlSolutions` proofs, examples, tests and audit code. The grant also covers his
Lean code in [v1.0.0](https://github.com/eladhazan/LeanRegret/tree/e6463ff5932a7c42832d342bf65a8833d6583802),
the revision linked from the books.

The grant excludes the books and solution guides, including their text, figures,
LaTeX sources and PDFs. Each book retains its own copyright and terms.
Third-party material and dependencies, including Mathlib and
[Lemmata](https://github.com/ZIB-IOL/lemmata), retain their own licenses.

## Source audit

The [source audit](docs/Audit.md) identifies the earlier commits used for
comparison. The [PDF mapping](docs/proof-links/README.md) records the
specific editions used to test navigation. No book PDF or LaTeX source
is bundled here.

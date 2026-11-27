# Public-release verification record

On 27 November 2026 the [verifier](../../../scripts/verify.py) was run from source on macOS arm64. A second run used a fresh directory with spaces in its name, no compiled project modules, an empty module output directory and a cleared process environment apart from the toolchain path, process search path, home directory, locale and Python user-site setting. Both runs produced the [same log](local-verification.log). This local result can be compared with the independently hosted [CI runs](https://github.com/Ts1ngyun/Project-Prometheus/actions/workflows/verify.yml).

- Lean 4.19.0, compiler source commit `6caaee842e9495688c1567e78c0e68dbb96942aa`; only its standard library is imported.
- Python 3.9.6 and Apple Clang 21.0.0, C++17. No Python packages or downloaded data were used in the theorem or finite checks.
- Run `python3 scripts/verify.py` from the repository root. The log includes every public theorem's axiom closure, both independently implemented census comparisons and the paper-table check. The semantic examples include Zhang's Figure 2 and an explicit divergence of the literal and quotient guards on repeated high symbols.
- To rebuild the paper, run `SOURCE_DATE_EPOCH=1795737600 tectonic paper.tex` from the manuscript directory with Tectonic 0.17.0. Its standard TeX bundle includes the plain BibTeX style. The final eight-page PDF was rendered with Poppler and inspected. Six bibliographic links and the public repository link were checked in the actual PDF. The final TeX and BibTeX runs reported zero undefined citations, unresolved references or overflowing boxes.

| Public manuscript file | SHA-256 |
|---|---|
| paper.pdf | `683b11bc5576804c42d3ec9e758c1fba57eed4d84dd69a68955a8af15b4c0bba` |
| paper.tex | `3ab7e138270956e2a905092791d1aa10e1f9720366bddb70fbe4e254423ef604` |
| references.bib | `fecb10936e43488207afa5cea335b83b0ae3c9dbf013b041158bce1a04e25993` |

# Project Prometheus

[中文说明](README.zh-CN.md) · [English paper](research/M06-extremal-stack-sorting/manuscript/paper.pdf) · [Reproduction instructions](REPRODUCIBILITY.md) · [Version 1.0.0](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/releases/tag/v1.0.0)

Human-directed, AI-driven mathematical and scientific discovery with formal verification and reproducible research. This archive makes each published study's argument, executable formalization, finite checks, and limitations available together.

## M06 · Extremality for the (123,132)-avoiding stack

Read a permutation through a stack that avoids the classical patterns 123 and 132, then apply the same operation to the output until a permutation on a cycle is reached. Let Mₙ be the permutations of length n with the longest wait. Which inputs have that property, and how do their numbers change between adjacent odd and even orders?

For every m ≥ 1, the number at length 2m equals m+1 times the number at length 2m−1. Deleting the last letter of any extremal even permutation and standardizing the remaining letters recovers its unique odd parent. The admissible final ranks are exactly m through 2m. The three clauses of Zhang's structural conjecture hold for every extremizer at a positive order precisely when that order is 1 or at least 5, using his cyclic indices. [Zhang's original questions, §4](https://arxiv.org/abs/2405.01854)

**Prior work.** Shivam Patel's public argument already gives the count, the trailing-rank bijection and the ordinary midpoint criterion. Its prefix and rank arguments also account for much of the structure. The contribution documented here is a proof using a factor map on all inputs that merges high ranks, a recursive test on the resulting words, and a kernel-checked development starting at the literal stack rule. The paper compares these arguments explicitly. [Patel's solution on MathDB](https://mathdb.com/p/362948/enumerative-conjecture-for-minimally-sorted-permutations)

A September 2026 public computation also recorded the small-order failures of 4.3 and finite tests of 4.4. This release does not claim their first observation. [TruReTuring computation](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5759660114)

## Evidence and study materials

- [English manuscript and source](research/M06-extremal-stack-sorting/manuscript/) and [Lean sources](research/M06-extremal-stack-sorting/lean/).
- [Computations](research/M06-extremal-stack-sorting/experiments/), [verification logs](research/M06-extremal-stack-sorting/verification/), [independent AI reviews](research/M06-extremal-stack-sorting/reviews/) and [priority search](research/M06-extremal-stack-sorting/originality/).
- [Chinese textbook and quick guide](research/M06-extremal-stack-sorting/learning/) for readers new to permutation patterns.

With Lean 4.19.0, Python 3 and a C++17 compiler installed, run `python3 scripts/verify.py`. The formal proofs cover all positive orders. Finite checks validate implementations and do not settle priority. The project does not give a closed formula at every odd order. No external human mathematical review is documented. See [human and AI contributions](AI-CONTRIBUTIONS.md) and the [CI run history](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/actions).

**Preprint status:** alphaXiv AI Track — pending submission by the account holder. The tagged GitHub artifact is independently citable; a preprint identifier can be added after publication.

**Cite:** Project Prometheus (2026). *A quotient-word proof and Lean verification of extremality for the (123,132)-avoiding stack*, v1.0.0. [Tagged release](https://github.com/Ts1ngyun/123-132-Avoiding-Stack-Extremality/releases/tag/v1.0.0) · [BibTeX](citation.bib) · [CITATION.cff](CITATION.cff). Software and formal proofs are MIT-licensed; original written materials use CC BY 4.0. [License scope](LICENSE)

## Phase II · Empirical software engineering

[CI Retry Evidence](https://github.com/Ts1ngyun/CI-Retry-Evidence) is the independent repository for comparing test selections from archived CI reports. [Study release and citation](https://github.com/Ts1ngyun/CI-Retry-Evidence/releases/tag/v1.0.0).

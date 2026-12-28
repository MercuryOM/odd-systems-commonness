# Column directions and commonness for two equations in an odd number of variables

**MercuryOM · Research preprint · Not peer reviewed**

[English paper](preprint/directions.pdf) · [LaTeX](preprint/directions.tex) · [Changes and reproduction](preprint/README.md) · [Formal criterion](Lean2/Natural.lean)

For an irredundant rational system with odd k ≥ 7 and exactly three column directions, Theorem 1 decides whether it is common over every sufficiently large prime field. In a tied case the failing primes contain a set of positive natural density. Failure of eventual commonness need not be read as a proof of eventual uncommonness.

Theorem 5 gives a fixed odd prime test for direction sizes (r,2,1,1), r odd and at least three. Theorem 7 proves existence of a finite description for equal odd sizes without listing it. Theorem 8 strengthens the negative result in some (3,3,1) cases. The general classification in [Dong, Li and Zhao, Question 1.12](https://arxiv.org/pdf/2404.17005v2#page=4) remains beyond this paper.

## Earlier results retained

- [Chinese proof note](proof/common.md) and [small checks](proof/check_common.py) from [v0.1-candidate](https://github.com/MercuryOM/odd-systems-commonness/tree/v0.1-candidate). Run `python -B proof/check_common.py` at the repository root.
- [Lean sources](Lean2/) from [v0.2-lean](https://github.com/MercuryOM/odd-systems-commonness/tree/v0.2-lean). [Archived version DOI](https://doi.org/10.5281/zenodo.25683232) refers to this earlier restricted result only.

Lean covers Theorem 2 over a fixed odd prime, odd k ≥ 5, independent rows, no zero columns and no forced equality of distinct coordinates. It quantifies over all positive dimensions and all functions into [0,1]. When every even-length list pairs, commonness is equivalent to all joint tests passing. With just one even-length list, pairing is also necessary. The stronger paper results have no end-to-end Lean verification. See [replay instructions](preprint/README.md).

AI systems contributed to mathematical development, proof construction, implementation, formalization, checking and writing. See Section 15 of the paper for details. No priority claim. Original work © MercuryOM. All rights reserved.

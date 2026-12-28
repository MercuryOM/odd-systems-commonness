# English preprint and verification guide

[Paper](directions.pdf) · [Self-contained LaTeX](directions.tex) · [Source and result checksums](SHA256SUMS)

## What changed since the two public versions

The baseline is [v0.2-lean](https://github.com/MercuryOM/odd-systems-commonness/commit/6a3961ea68f66700ee18fb8be619104165372596). It preserved [the earlier note](../proof/common.md) and added the fixed-prime formal development. The numbering below belongs to the English paper. “Added” is a comparison with these repository versions, without a priority claim.

|Paper|Relation to the baseline|
|---|---|
|Sections 2–3, equations (1)–(2)|Retain the odd-target constraints, Fourier identity, function formulation and rational stability argument. Equation (1) now also tests unpaired even lists. Each target uses a single weight vector for both inequalities.|
|Theorem 2|Restates the restricted result. The formal [necessity, failure and paired equivalence](../Lean2/Natural.lean), [shortest and unique cases](../Lean2/Ramsey.lean) and [singleton obstruction](../Lean2/Support.lean) predate the English paper.|
|Theorem 3|Adds coverage of unpaired even lists and replacement of all even sources by paired ones. The stronger necessity has no general converse here.|
|Proposition 4 and Lemma 6|Add a sufficient bound for mixed pairing and fixed-mean coefficient estimates. Section 8 also gives a sufficient condition with many singleton directions.|
|Theorem 1|Adds a decision for eventual commonness with exactly three directions, using the earlier single-source branch. If the two largest odd sizes tie and exactly one shortest list pairs, the general obstruction gives a positive-density subset of failing primes. It does not determine every remaining prime.|
|Theorem 5|Adds an exact fixed-field criterion for four directions (r,t,1,1) under at least one of three stated alternatives, including every t = 2 case with odd r ≥ 3. For t > 2, exactly one paired long list and necessary use of a long source for the odd target can fall outside the theorem.|
|Theorem 7 and Section 10|Add an orbit criterion and a uniform finite relation description for equal odd class sizes. One bad outcome at a good prime forces eventual failure here. The finite tree is existential. The box test may stall at zero gap.|
|Theorem 8 and Section 13|Add eventual failure for part of the (3,3,1) tie and a one-sided phase test. When d = 1 and the absolute-value group has rank two or three the stronger conclusion is unresolved here.|
|Examples 9–13|Add explicit calculations and regression scripts. The abstract table examples in [Example.lean](../Lean2/Example.lean) were already present. The new matrix computations have no formal certification.|
|Section 15|Documents scope and AI contributions. No change to Lean statements or proofs. The earlier version DOI identifies the earlier formal release.|

The general odd-variable problem remains open in this work. At seven variables the paper gives no explicit uniform eventual test for (3,1⁴), (2²,1³), (2,1⁵) or (1⁷). The number of partitions covered does not estimate the fraction of matrices decided.

## Reproduction from the repository root

Use Python 3.10 or newer with assertions enabled. The paper is a single file including its bibliography. The wrapper uses Tectonic 0.17.0, a fixed timestamp and bundled fonts. Omit --offline if the standard TeX resources are not cached.

    python -B preprint/build.py --offline
    python -B preprint/supplement/examples.py
    python -B preprint/supplement/check.py
    python -B preprint/supplement/check_three.py

Compare the JSON outputs as objects with [examples](supplement/examples.json), [tests](supplement/tests.json) and [phase](supplement/phase.json), respectively. These scripts check finite instances and samples of parameterized examples. A nonnegative grid cannot certify commonness.

For optional formal verification on Windows install the matching elan toolchain, including leanexport and leanchecker, and point F16_PACKAGES to the prebuilt dependency directory with revisions given in [the archived report](supplement/lean-audit.json). Run

    python -B Lean2/audit.py

The runner uses one Lean thread and a fresh check-* directory. The archived report is for the companion bundle. That bundle requires the environment variable explicitly, while the repository helper also offers a local default. This changes build.py's hash. The 39 Lean sources, toolchain pin and audit.py are identical. The replay uses the same Lean distribution. The downloaded standalone companion has its own BUILD.md and includes those modules. This repository reuses the existing Lean2 directory. Neither setup requires an AI service.

The root SHA256-proof.txt covers the original proof directory and current root README. The earlier v0.2-lean manifest retained the root README hash from v0.1-candidate. This update refreshes that entry. The preprint manifest covers its own directory except the manifest itself.

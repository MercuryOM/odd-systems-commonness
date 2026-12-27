# A Lean proof of a restricted commonness criterion for two equations

**MercuryOM · v0.2-lean · Research preprint · Not peer reviewed**

## Formal verification of the restricted criterion

For two independent equations over an odd prime field with an odd number of variables (at least five), no zero columns and no forced equality between distinct coordinates, the result concerns the random benchmark for all functions with values in [0,1] in every positive dimension.

When every even-length source table is paired, commonness is equivalent to passing all the joint linear-program tests. In the single-source case the pairing condition is itself necessary. This does not classify all systems in Question 1.12.

See [Two.paired_iff and Two.failure](Lean2/Natural.lean), [Two.unique_iff and Two.shortest_paired](Lean2/Ramsey.lean) and the [replay guide](Lean2/README.md). The original research note is retained below.

AI systems assisted proof development, programming, formalization, checking and writing. Original work © MercuryOM. All rights reserved.

---

## Earlier material

# A commonness criterion for restricted two-equation systems

**MercuryOM · Research candidate · Not peer reviewed**

Candidate classification for specified nondegenerate rank-two systems over odd prime fields with an odd number of variables. Pairing hypotheses are essential. No claim to settle all of Dong–Li–Zhao Question 1.12. Run python -B proof/check_common.py for small rational examples.

[Proof notes and supporting materials](proof/) in Chinese. References to earlier internal experiments may point outside this snapshot. No priority claim. AI systems contributed substantially to discovery, proofs, code, drafting and checks. Original work © MercuryOM. All rights reserved.

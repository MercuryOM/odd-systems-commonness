## Formal verification of the restricted criterion

For two independent equations over an odd prime field with an odd number of variables (at least five), no zero columns and no forced equality between distinct coordinates, the result concerns the random benchmark for all functions with values in [0,1] in every positive dimension.

When every even-length source table is paired, commonness is equivalent to passing all the joint linear-program tests. In the single-source case the pairing condition is itself necessary. This does not classify all systems in Question 1.12.

See [Two.paired_iff and Two.failure](Natural.lean), [Two.unique_iff and Two.shortest_paired](Ramsey.lean) and the [replay guide](README.md). The original research note is retained below.

The 39 Lean files are byte-identical to the locally checked snapshot. The internal audit checked axiom dependencies of 202 named statements and used leanchecker. This is not external peer review.

Windows with elan, Lean 4.38.0-rc1, Python 3 and Mathlib at c27054354a5b5b5c99b64672e14ffaab7d8ba28b. Set F16_PACKAGES to the absolute path of the matching prebuilt .lake/packages folder, then run python -B audit.py here with assertions enabled. The public build helper defaults to .lake/packages in this folder. The archive excludes machine-specific logs. AI systems assisted proof development, implementation and checks.

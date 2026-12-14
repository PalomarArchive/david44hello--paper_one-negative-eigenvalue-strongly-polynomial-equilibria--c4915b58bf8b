# Decoding orthant boundedness from local minima while preserving negative inertia

Can a point close to *any* local minimizer on a compact set decide whether a different quadratic is bounded below on an unbounded orthant? Lean proves that the answer is yes for the constructions in [Theorem 1.6](https://doi.org/10.5281/zenodo.25175114).

Start with any nonempty symmetric integer matrix B. An explicit positive diagonal shift and two simplex constructions preserve its number of negative eigenvalues, counted with multiplicity. This holds at every index, including two, and on both simplex tangent spaces. The reduction needs no strict copositivity promise.

| Original form on the nonnegative orthant | Shifted cube | Padded simplex | Doubled simplex |
|---|---|---|---|
| Bounded below | Only the origin | Only the slack vertex | Only the slack vertex |
| Unbounded below | Every local minimizer has a coordinate equal to 1 | Every local minimizer has zero slack | No local minimizer is isolated |

All three compact problems have local minimizers. The unique minimizers in the first row are strict. For any 0 ≤ δ < 1/2, a point within sup distance δ of any local minimizer on the cube or padded simplex determines the row, even if the point is infeasible.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The sole comparison covers the mathematical reduction. Complexity classifications, encoding costs, the Euclidean consequence and the one-negative-eigenvalue algorithm are outside it. The [supporting library](lean/CLAIM_MAP.tsv) contains twelve separate results and a circuit consistency example.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

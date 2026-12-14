# Reading the local minimum reduction

[OrthantReduction.local_min_dichotomy](RegistryChallenge.lean) is the sole comparison. The [proof](RegistrySolution.lean) covers the matrix construction in parts 1 and 2 of [Theorem 1.6](https://doi.org/10.5281/zenodo.25175114). See the [public v1.02 source](https://github.com/david44hello/paper_one-negative-eigenvalue-strongly-polynomial-equilibria/blob/v1.02/strongly_poly_vi_129_v1.02.tex), lines 281–288 and 1239–1291.

## Start with the original matrix

Let Z be a symmetric integer matrix on N ≥ 1 coordinates and let B be its real image. The integer W ≥ 1 can be any upper bound on the absolute entries. Set

```text
D = (N+1)! (N W)^(N+1),    ε = 1/(2 D),    C = B + ε I.
```

The input question asks whether xᵀBx is bounded below for all x ≥ 0. If it has a negative value, scaling the vector makes the value arbitrarily negative. Boundedness therefore implies copositivity, allowing equality at nonzero vectors. Adding εI gives strict positivity there. For example, B = 0 belongs to the bounded case and the shift gives ε times the squared norm.

For an unbounded input, normalize a negative vector by its coordinate sum. The compact simplex now has a minimizer p of negative value. On its support the stationarity system has a common multiplier equal to the minimum. Even for a singular system, symmetry fixes this multiplier across solutions. The determinant argument bounds its nonzero magnitude below by 1/((N+1)! W^(N+1)). Since ‖p‖₂² ≤ 1, the shifted form at p is still at most −ε.

The rational root test makes every nonempty principal submatrix of C nonsingular. An integer characteristic polynomial and the eigenvalue magnitude bound N W keep all nonzero eigenvalues away from zero by more than ε. The shift sends zero eigenvalues to positive values and preserves every negative one in sign.

## Three compact problems

The negative index counts strictly negative eigenvalues with multiplicity. All three constructions preserve that count, including the case of exactly two. For a simplex the statement checks both the ambient matrix and its restriction using tangent columns eᵢ − eₛ, with s the slack index. Compactness and continuity give an actual local minimizer in each problem.

| Domain | Objective |
|---|---|
| Unit cube | xᵀCx |
| Simplex with coordinates (x,s) | xᵀCx |
| Simplex with coordinates (u,v,s) | (u+v)ᵀC(u+v) |

All minima in the statement are relative to the feasible domain. When the input is bounded below, radial contraction rules out every point except the origin on the cube and the slack vertex on either simplex. The surviving minimum is strict in each case.

When the input is unbounded below, a negative direction rules out the origin and the slack vertex. At a local minimum away from the outer boundary, radial movement in both directions would force zero value. Stationarity on the positive support would then contradict principal nonsingularity. Consequently every cube local minimizer has a coordinate equal to one and every padded simplex local minimizer has zero slack. On the doubled simplex, transferring weight between two copies preserves the sum and furnishes nearby local minimizers. None is isolated.

## Decode the answer

Suppose 0 ≤ δ < 1/2. The approximate point y may be infeasible. The promise is only that there exists a local minimizer within coordinatewise error δ.

- **Cube.** Boundedness holds exactly when every coordinate of y is at most δ. On the unbounded side at least one coordinate is at least 1−δ.
- **Padded simplex.** Boundedness holds exactly when the slack coordinate of y is at least 1−δ. On the unbounded side it is at most δ.
- **Doubled simplex.** Boundedness holds exactly when an isolated local minimizer exists. The paper calls **no isolated minimizer** the YES outcome in part 2, so its YES outcome corresponds to an unbounded original form.

The theorem takes the integer instance as input. It does not formalize the Chen–Xia reduction from Subset Sum, rational encoding costs, the Euclidean implication, NP or coNP classifications, PPAD results or the strongly polynomial algorithms.

## Supporting results

The [claim map](CLAIM_MAP.tsv) lists twelve supporting declarations and a four-gate circuit consistency example. The first six concern the inertia-one characterization, frozen problems, envelopes, certificates, logarithmic comparisons and games. The next four concern circuit, game, complementarity and cube reductions under the displayed hypotheses.

The comparison adapts the [definitions](StronglyPolyVI/Core/Basic.lean), [integer perturbation and Cramer calculation](StronglyPolyVI/Theorems/T11_IntegerPerturbationCramer.lean) and [local geometry](StronglyPolyVI/Theorems/T12_LocalMinSeparation.lean). It supplies an optimizer, derives both alternatives from orthant boundedness and generalizes the inertia argument to arbitrary index. No supporting module is imported by the compared proof.

## Checking the result

See [How to verify](README.md) and [PrintAxioms](PrintAxioms.lean). The permitted axioms are propositional extensionality, classical choice and quotient soundness. The independent statement module has one deliberate placeholder and is excluded from proof replay. For the extended comparison use `lake comparator --paranoid`.

With ripgrep, GNU time and the checkers installed, `bash scripts/kernel_replay.sh` performs native replay and checks the declaration export. The inventory covers the public, server and private parts of the modules. All 774 requests from the 15 proof modules were covered, for 763 distinct safe names. The export includes the mathematical definition of `StronglyPolyVI.evalGate`. Its compiler-generated `_unsafe_rec` helper was skipped.

The six export runs use `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `con-leche`, `con-ron` and bundled NanoDa. The script gives each of `con-leche` and `con-ron` the export file alone. Both report their default mode as `--verified`.

For a seventh run, pass `StronglyPolyVI_export.ndjson.nanoda.json` from the new run directory under `.lake/kernel_replay/` to standalone NanoDa 0.4.32. In the separate batch procedure with the default single batch, the corresponding file is `batches/all/export.ndjson.nanoda.json` relative to the run directory. The two NanoDa runs use different versions of the same checker. All seven export runs passed for these Lean inputs. Both versions of NanoDa reported zero type-checking errors and a separate pretty-printer error, “Unable to print axioms”. The Lean probes list the axioms directly.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

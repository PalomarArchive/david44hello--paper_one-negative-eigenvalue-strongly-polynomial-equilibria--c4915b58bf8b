# Decoding orthant boundedness from local minima while preserving negative inertia

The [single compared theorem](RegistryChallenge.lean) proves the mathematical reduction in [Theorem 1.6](https://doi.org/10.5281/zenodo.25175114) for arbitrary symmetric integer matrices of positive size. The negative index is preserved, including index two. Without a strict promise, boundedness below on the nonnegative orthant is equivalent to existence of an isolated local minimizer on the doubled simplex. Any point at sup distance at most δ from any local minimizer of the cube or padded simplex construction determines boundedness whenever 0 ≤ δ < 1/2.

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains both decisions and identifies the [twelve supporting results and one consistency example](CLAIM_MAP.tsv). The comparison excludes the discrete hardness source, complexity classifications, bit costs, Euclidean consequence and strongly polynomial algorithms.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder. The solution and supporting library have none. The command checks axiom dependencies for 14 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

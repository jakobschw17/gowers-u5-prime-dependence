# Source acknowledgments

Jakob Schwarzmaier directed and curated the 2026 project [*A polynomial inverse theorem for the fifth Gowers norm*](https://doi.org/10.5281/zenodo.25150791). OpenAI Codex generated its mathematical argument, manuscript, formalization and the present adaptation. The original software is distributed under [Apache 2.0](LICENSE). See the [original attribution notice](https://github.com/jakobschw17/polynomial-gowers-u5/blob/2656ca5d1ee3a4b0f9197bc8c12c8c1f00864880/NOTICE.md).

## Ported proof

The order-five obstruction comes from [commit 2656ca5d1ee3a4b0f9197bc8c12c8c1f00864880](https://github.com/jakobschw17/polynomial-gowers-u5/tree/2656ca5d1ee3a4b0f9197bc8c12c8c1f00864880). This repository includes the following 32 support modules in full, with changes for Lean 4.36.0.

| Here | Source under the original repository's `lean/` directory |
| --- | --- |
| `Bound*.lean` | `prime-lean/` modules imported by or defining `BoundOrdinary` |
| `ClassicSpec.lean` | `high-prime/ClassicSpec.lean` |
| `CubeSpec.lean` | `lean-bridge/Challenge.lean` |
| `UFive/*.lean` | Corresponding modules under `lean-bridge/UFive/` |

The port adds module headers, public imports, public sections, change notices and the `CubeSpec` rename. It makes the identity ring homomorphism explicit in `UFive.Top`, simplifies it in `UFive.Slices` and updates an induction case label in `UFive.Compression`. The real-exponent formulation and the comparison with Formal Conjectures are additional work. No PFR subtree, manuscript or earlier verification logs are bundled.

## Adapted statement

Copyright 2026 The Formal Conjectures Authors. The five definitions in both `Challenge.lean` and `Solution.lean` and the proposition inside the last negation come from [Google DeepMind Formal Conjectures, commit d3b74b2516d5aff14ed558968a7459b6718af234](https://github.com/google-deepmind/formal-conjectures/tree/d3b74b2516d5aff14ed558968a7459b6718af234), under [Apache 2.0](LICENSE).

* [Data/ZMod/Fp.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Data/ZMod/Fp.lean) supplies the coordinate abbreviation.
* [Combinatorics/Additive/GowersNorm.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Combinatorics/Additive/GowersNorm.lean) supplies the multiplicative derivative.
* [GreensOpenProblems/56.lean](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/GreensOpenProblems/56.lean) supplies the iterated derivative, normalized moment, correlation and main statement.

We adapted imports and documentation, extracted the required definitions, negated the main proposition and stated the quantitative and degree-four results separately. Lean, Mathlib and their dependencies retain their respective licenses.

# Moments of plane section areas in dimension three

A Lean 4 proof of concavity and non-concavity statements for the moments of the areas of the plane sections of a convex
body in `ℝ³`.

For a compact convex set `K ⊂ ℝ³` with nonempty interior and `q > 0`, let `J_q(K)` be the average over all unit vectors
`n` of `∫ |K ∩ {x : ⟪n, x⟫ = r}|^q dr`, where `|·|` is the area. The functional is homogeneous of degree `1 + 2q`. The
question is whether

`J_q((1-t)K + tL)^(1/(1+2q)) ≥ (1-t) J_q(K)^(1/(1+2q)) + t J_q(L)^(1/(1+2q))`   (*)

holds for the Minkowski sum. This is the case of planes in `ℝ³` of Problem 10.3 of H. Li, Y. Wan and Y. Zhang.

## Result

All theorems are in the namespace `PlaneSections`. The bodies `K`, `L` are arbitrary, and `0 < t < 1`.

- `sectionMoment_concave`: (*) holds for `0 < q ≤ 5/2` and for `q = 3`, with equality if and only if `K` and `L` are
  homothetic.
- `avgMoment_concave`: for `0 < q ≤ 5/2` the same is true if the uniform distribution of the normal is replaced by any
  nonzero finite measure on the sphere.
- `pencilMoment_concave`: for `q = 3` the same is true if the plane is uniform among the planes parallel to a random line
  whose distribution is arbitrary.
- `sectionMoment_not_concave`: for every real `q ≥ 8` there is `R > 0` such that (*) fails at `t = 1/2` for the boxes with
  half side lengths `(R, 11/10, 9/10)` and `(R, 9/10, 11/10)`. The number `R` depends on `q`.

## What is not proved

- Concavity for `5/2 < q < 3`. An informal proof exists, but it is not formalized.
- Failure of concavity for exponents below 8. There is an informal proof for `q ≥ 7.579`, part of which is the finite
  computation in `computation/`. It is not formalized, and the program is not connected with the Lean proofs.
- Stability estimates for `5/2 ≤ q ≤ 3`. An informal proof exists, but it is not formalized.
- The remaining exponents. We do not know whether (*) holds for `q` slightly larger than 3.

## Relation to earlier work

- H. Li, Y. Wan, Y. Zhang, *Brunn-Minkowski inequalities for chord integrals*,
  [arXiv:2611.34385](https://arxiv.org/abs/2611.34385), version 2. Problem 10.3 asks for the exponents in all dimensions.
  In the case treated here the paper proves the inequality for `1 ≤ q ≤ 3/2` and for `q = 2`. For `q = 1` it is the
  Brunn-Minkowski inequality.
- E. Badalov, *Nonuniqueness for chord and higher-dimensional intersection measures*, figshare, 5 December 2026,
  [doi:10.6084/m9.figshare.35232295](https://doi.org/10.6084/m9.figshare.35232295). Theorem 3 gives counterexamples for all
  real `q ≥ 20`. So the failure for large `q` is not new; the range `8 ≤ q < 20` is what is added here.

A limited search in December 2026 found no earlier proof of the concavity for the other exponents and no earlier Lean
formalization. MathSciNet and zbMATH were not searched. This does not establish priority.

## Method

- **Reduction.** By homogeneity it is enough to prove a midpoint inequality for two bodies of the same volume. It is
  extended to all pairs and all `t` by an argument with the volume polynomial (`Chord.lean`, `Segment.lean`).
- **`0 < q ≤ 5/2`.** For a fixed normal, the planes of the two bodies which cut off the same volume are paired. The
  Brunn-Minkowski inequality in the plane and a pointwise inequality give the midpoint inequality
  (`Transport.lean`, `Power.lean`).
- **`q = 3`.** The average over the planes parallel to a line is written as an integral over three collinear points in the
  projection along the line. The superlevel sets are bodies in `ℝ⁶`, to which the Brunn-Minkowski inequality is applied
  (`Pencil.lean`, `Triple.lean`, `Layer.lean`, `Cubic.lean`).
- **Equality.** Bodies of equal volume whose midpoint has the same volume are translates of each other (`VolumeEq.lean`).
- **`q ≥ 8`.** For `R → ∞` the ratio of the moments becomes a quotient of one-dimensional integrals with a decreasing
  weight. A polynomial inequality and a sign change argument give the claim, without numerical computation
  (`Boxes.lean`, `Unimodal.lean`, `Weight.lean`).

## Files

- `Challenge.lean`: the definitions and the four statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `PlaneSections/`: the development. `PlaneSections/Vendor/` is third-party code, described below.
- `docs/statement-map.md`: which mathematical steps are proved.
- `computation/`: a Python program for the informal argument below `q = 8`.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is not used.

To check the project, install [elan](https://github.com/leanprover/elan) and run

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The last command needs Linux with `bwrap`.

## Included third-party code

The directory `PlaneSections/Vendor/` contains a proof of the Prékopa-Leindler and Brunn-Minkowski inequalities by
Jonathan Ho, from [isoperimetric](https://github.com/hojonathanho/isoperimetric), commit
`29768f8beeaf17295cdf3853d37da35d7e2b0a5f`, Apache-2.0. The files were ported to a later Mathlib by William M. Feldman and
are taken from [gmt-foundations](https://github.com/willmfeldman/gmt-foundations), also Apache-2.0. His changes are listed
at the beginning of each file. For this project the import paths and the reference to this README were changed. Neither
author was involved in this project.

## How this was produced

Author and maintainer: Yoshitsugu Kojima ([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The mathematical arguments come from unpublished informal notes generated with AI systems at the request of the
maintainer. Claude Opus 5.6 (Anthropic) wrote the Lean development and the public statements, found the argument for
`q ≥ 8` with fixed side ratios, and prepared this repository. No human expert has reviewed the work, and it has not been
peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.

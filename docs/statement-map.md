# Statement map

The compared theorems are `PlaneSections.sectionMoment_concave`, `avgMoment_concave`, `pencilMoment_concave` and
`sectionMoment_not_concave`.

## Definitions

| Mathematical object | Lean |
|---|---|
| Compact convex set with nonempty interior | `Body` |
| `(1-t)K + tL` | `mix` |
| Area of the section by `{x : ⟪n, x⟫ = r}` | `sectionArea` |
| Moment averaged over the uniform normal | `sectionMoment` |
| Moment integrated against a measure on the sphere | `avgMoment` |
| Moment for planes parallel to a random line | `pencilMoment` |

## Concavity

| Mathematical step | Lean | Status |
|---|---|---|
| Brunn-Minkowski inequality for compact sets | `bm_real`, `bm_min` | proved, from the included third-party code |
| Midpoint inequality for equal volumes implies concavity | `concave_of_chords`, `Admissible.concave` | proved |
| Equality of volumes of `K`, `L` and the midpoint implies that `L` is a translate of `K` | `translate_of_volume` | proved |
| Midpoint inequality for a fixed normal, `0 < q ≤ 5/2` | `moment_mid`, `admissible_low` | proved |
| Third moment over the planes parallel to a line as an integral over collinear triples | `pencil`, `pencil_moment` | proved |
| Interpolation of the superlevel sets in `ℝ⁶` | `heights_mix`, `quantile_mix`, `layer_mix` | proved |
| Midpoint inequality for triples | `triple_mid`, `pencil_mid` | proved |
| The uniform normal as a pencil with uniform line | `toSphere_eq`, `admissible_sphere_three` | proved |
| Concavity and equality for `0 < q ≤ 5/2` and `q = 3` | `sectionMoment_concave` | proved |
| Any distribution of the normal, `0 < q ≤ 5/2` | `avgMoment_concave` | proved |
| Any distribution of the line, `q = 3` | `pencilMoment_concave` | proved |
| Concavity for `5/2 < q < 3` | none | not formalized |
| Stability for `5/2 ≤ q ≤ 3` | none | not formalized |

## Failure of concavity

| Mathematical step | Lean | Status |
|---|---|---|
| Moments of a box through the density of a linear functional on a cube | `dirMoment_box`, `avgE_box` | proved |
| From the sphere to an affine chart | `exists_chart`, `exists_boxChart` | proved |
| The weight is nonincreasing | `dens_anti` | proved |
| Polynomial inequality for `q ≥ 8` and side ratio `11/9` | `weight_ineq` | proved |
| Sign change argument | `weighted_lt` | proved |
| Failure for every real `q ≥ 8` | `sectionMoment_not_concave` | proved |
| Failure for `7.578... < q < 8` | none | not formalized |
| One pair of boxes for all `q ≥ 7.579` | none | not formalized |
| The program in `computation/` | none | not connected with Lean |

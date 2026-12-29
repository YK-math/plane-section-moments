module

public import Mathlib

@[expose] public section

/-!
# Concavity of the moments of plane section areas in `ℝ³`

For a convex body `K` in `ℝ³` and `q > 0`, let `J_q(K)` be the average over all unit vectors `n` of
`∫ |K ∩ {x | ⟪n, x⟫ = r}| ^ q dr`, where `|·|` is the area. The functional `J_q` is homogeneous of
degree `1 + 2q`. The theorems state

* for `0 < q ≤ 5/2` and for `q = 3`, that `J_q ^ (1 / (1 + 2q))` is concave under Minkowski
  addition, with equality only for homothetic bodies;
* the same for `0 < q ≤ 5/2` and any distribution of the unit normal;
* the same for `q = 3` and planes that are uniform among the planes parallel to a random line;
* that the concavity of `J_q ^ (1 / (1 + 2q))` fails for every `q ≥ 8`.
-/

open MeasureTheory Set Module Metric
open scoped Pointwise

namespace PlaneSections

/-- A compact convex set with nonempty interior. -/
structure Body {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  int : (interior K).Nonempty

/-- The Minkowski combination `(1-t)A + tB`. -/
def mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : ℝ) (A B : Set V) : Set V :=
  (1 - t) • A + t • B

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The area of the section of `K` by the plane `{x | ⟪n, x⟫ = r}` for a unit vector `n`,
measured by the Euclidean area of the parallel plane through the origin. -/
noncomputable def sectionArea (K : Set E3) (n : E3) (r : ℝ) : ℝ :=
  volume.real {y : (ℝ ∙ n)ᗮ | (y : E3) + r • n ∈ K}

/-- Homothetic bodies. -/
def Homothetic (K L : Set E3) : Prop := ∃ a : ℝ, 0 < a ∧ ∃ c : E3, L = c +ᵥ a • K

/-- The `q`-th moment of the areas of the plane sections of `K`, averaged over the unit normals
with respect to the normalized spherical measure. -/
noncomputable def sectionMoment (q : ℝ) (K : Set E3) : ℝ :=
  ⨍ n : sphere (0 : E3) 1, (∫ r : ℝ, sectionArea K n r ^ q) ∂(volume : Measure E3).toSphere

/-- The integral over the unit normals of the `q`-th moments of the section areas:
`∫ (∫ |K ∩ {x : ⟪n, x⟫ = r}| ^ q dr) dμ(n)`. The measure `μ` need not be normalized. -/
noncomputable def avgMoment (μ : Measure (sphere (0 : E3) 1)) (q : ℝ) (K : Set E3) : ℝ :=
  ∫ n : sphere (0 : E3) 1, (∫ r : ℝ, sectionArea K n r ^ q) ∂μ

/-- The average of the `q`-th moments of the section areas over random planes: `ω` is distributed
according to `ρ`, the line `ℓ(ω)` is the orthogonal complement of the orthonormal vectors `u ω`
and `w ω`, and the plane is chosen uniformly among the planes parallel to `ℓ(ω)`, that is, its
normal is `-sin θ • u ω + cos θ • w ω` with `θ` uniform in `(-π, π)`. The measure in `θ` is not
normalized. -/
noncomputable def pencilMoment {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (u w : Ω → E3)
    (q : ℝ) (K : Set E3) : ℝ :=
  ∫ p : Ω × ℝ, (∫ r : ℝ, sectionArea K (-Real.sin p.2 • u p.1 + Real.cos p.2 • w p.1) r ^ q)
    ∂(ρ.prod (volume.restrict (Ioo (-Real.pi) Real.pi)))

/-- The box with half side lengths `a`. -/
def box (a : Fin 3 → ℝ) : Set E3 := {x | ∀ i, |x i| ≤ a i}

/-- Concavity for `0 < q ≤ 5/2` and for `q = 3`, with the equality case. -/
theorem sectionMoment_concave {q : ℝ} (hq : (0 < q ∧ q ≤ 5 / 2) ∨ q = 3) {K L : Set E3}
    (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * sectionMoment q K ^ (1 + 2 * q)⁻¹ + t * sectionMoment q L ^ (1 + 2 * q)⁻¹
        ≤ sectionMoment q (mix t K L) ^ (1 + 2 * q)⁻¹ ∧
      ((1 - t) * sectionMoment q K ^ (1 + 2 * q)⁻¹ + t * sectionMoment q L ^ (1 + 2 * q)⁻¹
        = sectionMoment q (mix t K L) ^ (1 + 2 * q)⁻¹ ↔ Homothetic K L) := by
  sorry

/-- For `0 < q ≤ 5/2` the unit normal may have any distribution. -/
theorem avgMoment_concave {μ : Measure (sphere (0 : E3) 1)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 5 / 2) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * avgMoment μ q K ^ (1 + 2 * q)⁻¹ + t * avgMoment μ q L ^ (1 + 2 * q)⁻¹
        ≤ avgMoment μ q (mix t K L) ^ (1 + 2 * q)⁻¹ ∧
      ((1 - t) * avgMoment μ q K ^ (1 + 2 * q)⁻¹ + t * avgMoment μ q L ^ (1 + 2 * q)⁻¹
        = avgMoment μ q (mix t K L) ^ (1 + 2 * q)⁻¹ ↔ Homothetic K L) := by
  sorry

/-- For `q = 3` the plane may be uniform among the planes parallel to a random line, where the line
has any distribution. -/
theorem pencilMoment_concave {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) {u w : Ω → E3} (hu : Measurable u) (hw : Measurable w)
    (ho : ∀ ω, Orthonormal ℝ ![u ω, w ω]) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * pencilMoment ρ u w 3 K ^ (1 / 7 : ℝ) + t * pencilMoment ρ u w 3 L ^ (1 / 7 : ℝ)
        ≤ pencilMoment ρ u w 3 (mix t K L) ^ (1 / 7 : ℝ) ∧
      ((1 - t) * pencilMoment ρ u w 3 K ^ (1 / 7 : ℝ) + t * pencilMoment ρ u w 3 L ^ (1 / 7 : ℝ)
        = pencilMoment ρ u w 3 (mix t K L) ^ (1 / 7 : ℝ) ↔ Homothetic K L) := by
  sorry

/-- For every `q ≥ 8` the concavity inequality fails at the midpoint for two boxes with half side
lengths `(R, 11/10, 9/10)` and `(R, 9/10, 11/10)`. -/
theorem sectionMoment_not_concave {q : ℝ} (hq : 8 ≤ q) : ∃ R : ℝ, 0 < R ∧
    sectionMoment q (mix (1/2) (box ![R, 11/10, 9/10]) (box ![R, 9/10, 11/10])) ^ (1 + 2 * q)⁻¹
      < (1 - 1/2) * sectionMoment q (box ![R, 11/10, 9/10]) ^ (1 + 2 * q)⁻¹
        + 1/2 * sectionMoment q (box ![R, 9/10, 11/10]) ^ (1 + 2 * q)⁻¹ := by
  sorry

end PlaneSections

end

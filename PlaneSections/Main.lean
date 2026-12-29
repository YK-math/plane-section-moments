module

public import Mathlib
public import PlaneSections.Segment
public import PlaneSections.Cubic

@[expose] public section

/-!
# Concavity of the moments of plane section areas
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

theorem Admissible.const_mul {J : Set E3 → ℝ} {h c : ℝ} (A : Admissible J h) (hc : 0 < c) :
    Admissible (fun K => c * J K) h where
  one_le := A.one_le
  pos hK := mul_pos hc (A.pos hK)
  mono hK hL hs := mul_le_mul_of_nonneg_left (A.mono hK hL hs) hc.le
  smul hK ha := by rw [A.smul hK ha]; ring
  vadd c' hK := by rw [A.vadd c' hK]
  mid hK hL hV := by
    have := mul_le_mul_of_nonneg_left (A.mid hK hL hV) hc.le
    calc _ = _ := by ring
      _ ≤ _ := this
  mid_lt hK hL hV hn := by
    have := mul_lt_mul_of_pos_left (A.mid_lt hK hL hV hn) hc
    calc _ = _ := by ring
      _ < _ := this

/-- The `q`-th moment of the areas of the plane sections of `K`, averaged over the unit normals
with respect to the normalized spherical measure. -/
noncomputable def sectionMoment (q : ℝ) (K : Set E3) : ℝ :=
  ⨍ n : sphere (0 : E3) 1, (∫ r : ℝ, sectionArea K n r ^ q) ∂(volume : Measure E3).toSphere

theorem admissible_sectionMoment {q : ℝ} (hq : (0 < q ∧ q ≤ 5 / 2) ∨ q = 3) :
    Admissible (sectionMoment q) (1 + 2 * q) := by
  have hc : 0 < ((volume : Measure E3).toSphere.real univ)⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero (volume : Measure E3)))
      (measure_ne_top _ _))
  have e : sectionMoment q = fun K =>
      ((volume : Measure E3).toSphere.real univ)⁻¹ * avgMoment (volume : Measure E3).toSphere q K := by
    funext K; rw [sectionMoment, average_eq, smul_eq_mul]; rfl
  rw [e]
  rcases hq with ⟨h0, h1⟩ | rfl
  · exact (admissible_low (Measure.toSphere_ne_zero _) h0 h1).const_mul hc
  · exact admissible_sphere_three.const_mul hc

/-- **Main theorem.** For `0 < q ≤ 5/2` and for `q = 3`, the moment `J` of order `q` of the areas
of plane sections satisfies `J((1-t)K + tL)^(1/(1+2q)) ≥ (1-t) J(K)^(1/(1+2q)) + t J(L)^(1/(1+2q))`
for convex bodies `K, L` in `ℝ³`, with equality only for homothetic bodies. -/
theorem sectionMoment_concave {q : ℝ} (hq : (0 < q ∧ q ≤ 5 / 2) ∨ q = 3) {K L : Set E3}
    (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * sectionMoment q K ^ (1 + 2 * q)⁻¹ + t * sectionMoment q L ^ (1 + 2 * q)⁻¹
        ≤ sectionMoment q (mix t K L) ^ (1 + 2 * q)⁻¹ ∧
      ((1 - t) * sectionMoment q K ^ (1 + 2 * q)⁻¹ + t * sectionMoment q L ^ (1 + 2 * q)⁻¹
        = sectionMoment q (mix t K L) ^ (1 + 2 * q)⁻¹ ↔ Homothetic K L) :=
  (admissible_sectionMoment hq).concave hK hL h0 h1

/-- For `0 < q ≤ 5/2` the same holds for every nonzero finite measure on the unit normals. -/
theorem avgMoment_concave {μ : Measure (sphere (0 : E3) 1)} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {q : ℝ} (hq : 0 < q) (hq' : q ≤ 5 / 2) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * avgMoment μ q K ^ (1 + 2 * q)⁻¹ + t * avgMoment μ q L ^ (1 + 2 * q)⁻¹
        ≤ avgMoment μ q (mix t K L) ^ (1 + 2 * q)⁻¹ ∧
      ((1 - t) * avgMoment μ q K ^ (1 + 2 * q)⁻¹ + t * avgMoment μ q L ^ (1 + 2 * q)⁻¹
        = avgMoment μ q (mix t K L) ^ (1 + 2 * q)⁻¹ ↔ Homothetic K L) :=
  (admissible_low hμ hq hq').concave hK hL h0 h1

/-- For `q = 3` the same holds for the normals of the planes obtained by choosing a line from an
arbitrary nonzero finite measure and then a uniformly distributed plane parallel to the line. -/
theorem planeMeasure_concave {Ω : Type*} [MeasurableSpace Ω] (ℓ : LineFamily Ω) {ρ : Measure Ω}
    [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * avgMoment (planeMeasure ℓ ρ) 3 K ^ (1 + 2 * (3:ℝ))⁻¹
        + t * avgMoment (planeMeasure ℓ ρ) 3 L ^ (1 + 2 * (3:ℝ))⁻¹
        ≤ avgMoment (planeMeasure ℓ ρ) 3 (mix t K L) ^ (1 + 2 * (3:ℝ))⁻¹ ∧
      ((1 - t) * avgMoment (planeMeasure ℓ ρ) 3 K ^ (1 + 2 * (3:ℝ))⁻¹
        + t * avgMoment (planeMeasure ℓ ρ) 3 L ^ (1 + 2 * (3:ℝ))⁻¹
        = avgMoment (planeMeasure ℓ ρ) 3 (mix t K L) ^ (1 + 2 * (3:ℝ))⁻¹ ↔ Homothetic K L) :=
  (admissible_cubic ℓ hρ).concave hK hL h0 h1

end PlaneSections
end

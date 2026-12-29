module

public import Mathlib
public import PlaneSections.Main

@[expose] public section

/-!
# The case `q = 3` for pencils of planes, in explicit form
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- The average of the `q`-th moments of the section areas over random planes: `ω` is distributed
according to `ρ`, the line `ℓ(ω)` is the orthogonal complement of the orthonormal vectors `u ω`
and `w ω`, and the plane is chosen uniformly among the planes parallel to `ℓ(ω)`, that is, its
normal is `-sin θ • u ω + cos θ • w ω` with `θ` uniform in `(-π, π)`. The measure in `θ` is not
normalized. -/
noncomputable def pencilMoment {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (u w : Ω → E3)
    (q : ℝ) (K : Set E3) : ℝ :=
  ∫ p : Ω × ℝ, (∫ r : ℝ, sectionArea K (-Real.sin p.2 • u p.1 + Real.cos p.2 • w p.1) r ^ q)
    ∂(ρ.prod (volume.restrict (Ioo (-Real.pi) Real.pi)))

theorem avgMoment_planeMeasure {Ω : Type*} [MeasurableSpace Ω] (ℓ : LineFamily Ω) {ρ : Measure Ω}
    [IsFiniteMeasure ρ] (q : ℝ) {K : Set E3} (hK : MeasurableSet K) :
    avgMoment (planeMeasure ℓ ρ) q K = pencilMoment ρ ℓ.u ℓ.w q K := by
  have hm : StronglyMeasurable fun n : sphere (0 : E3) 1 => ∫ r : ℝ, sectionArea K n r ^ q :=
    StronglyMeasurable.integral_prod_right'
      (f := fun p : sphere (0 : E3) 1 × ℝ => sectionArea K p.1 p.2 ^ q)
      ((measurable_sectionArea hK).pow_const q).stronglyMeasurable
  rw [avgMoment, planeMeasure, integral_map (measurable_normal ℓ).aemeasurable
    hm.aestronglyMeasurable]
  rfl

/-- **The case `q = 3` for pencils of planes.** The line is distributed according to an arbitrary
nonzero finite measure, and the plane is uniform among the planes parallel to the line. -/
theorem pencilMoment_concave {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    (hρ : ρ ≠ 0) {u w : Ω → E3} (hu : Measurable u) (hw : Measurable w)
    (ho : ∀ ω, Orthonormal ℝ ![u ω, w ω]) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * pencilMoment ρ u w 3 K ^ (1 / 7 : ℝ) + t * pencilMoment ρ u w 3 L ^ (1 / 7 : ℝ)
        ≤ pencilMoment ρ u w 3 (mix t K L) ^ (1 / 7 : ℝ) ∧
      ((1 - t) * pencilMoment ρ u w 3 K ^ (1 / 7 : ℝ) + t * pencilMoment ρ u w 3 L ^ (1 / 7 : ℝ)
        = pencilMoment ρ u w 3 (mix t K L) ^ (1 / 7 : ℝ) ↔ Homothetic K L) := by
  have h := planeMeasure_concave ⟨u, w, hu, hw, ho⟩ hρ hK hL h0 h1
  rw [avgMoment_planeMeasure _ _ hK.compact.measurableSet,
    avgMoment_planeMeasure _ _ hL.compact.measurableSet,
    avgMoment_planeMeasure _ _ (isCompact_mix hK.compact hL.compact).measurableSet,
    show (1 + 2 * (3:ℝ))⁻¹ = 1 / 7 by norm_num] at h
  exact h

end PlaneSections
end

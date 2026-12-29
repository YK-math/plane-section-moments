module

public import Mathlib
public import PlaneSections.Frame
public import PlaneSections.Transport

@[expose] public section

/-!
# Equality in the volume inequality for bodies of equal volume
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

theorem indicator_slice (S : Set (ℝ × (ℝ × ℝ))) (r : ℝ) :
    (fun p : ℝ × ℝ => S.indicator (fun p : ℝ × (ℝ × ℝ) => p.1) (r, p))
      = (slice S r).indicator (fun _ => r) := by
  ext p
  by_cases hp : (r, p) ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ slice S r from hp)]
  · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ slice S r from hp)]

theorem first_moment {S : Set (ℝ × (ℝ × ℝ))} (hS : IsCompact S) :
    ∫ p in S, p.1 = ∫ r, r * area S r := by
  have hi : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => p.1) S :=
    continuous_fst.continuousOn.integrableOn_compact hS
  rw [← integral_indicator hS.measurableSet, Measure.volume_eq_prod, integral_prod]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [indicator_slice]
    rw [integral_indicator (isCompact_slice hS r).measurableSet, setIntegral_const, smul_eq_mul,
      mul_comm]; rfl
  · exact (integrable_indicator_iff hS.measurableSet).2 hi

theorem integrable_mul_area {S : Set (ℝ × (ℝ × ℝ))} (hS : IsCompact S) :
    Integrable (fun r => r * area S r) := by
  have hi : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => p.1) S :=
    continuous_fst.continuousOn.integrableOn_compact hS
  have h2 := ((integrable_indicator_iff hS.measurableSet).2 hi)
  rw [Measure.volume_eq_prod] at h2
  refine h2.integral_prod_left.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [indicator_slice]
  rw [integral_indicator (isCompact_slice hS r).measurableSet, setIntegral_const, smul_eq_mul,
    mul_comm]; rfl

theorem integral_area {S : Set (ℝ × (ℝ × ℝ))} (hS : IsCompact S) :
    ∫ r, area S r = volume.real S := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (area_nonneg S))
    (measurable_area hS).aestronglyMeasurable, lintegral_area hS]; rfl

theorem integrable_area {S : Set (ℝ × (ℝ × ℝ))} (hS : IsCompact S) : Integrable (area S) := by
  refine ⟨(measurable_area hS).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (area_nonneg S)), lintegral_area hS]
  exact hS.measure_lt_top

/-- What equality gives in one direction. -/
theorem direction_data {K L : Set E3} (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hV : volume.real K = volume.real L) (hM : volume.real (mix t K L) ≤ volume.real K)
    {n : E3} (hn : ‖n‖ = 1) :
    ∃ κ hi, (∀ x ∈ K, ⟪n, x⟫ ≤ hi) ∧ (∃ x ∈ K, ⟪n, x⟫ = hi) ∧ (∀ y ∈ L, ⟪n, y⟫ ≤ hi + κ) ∧
      (∃ y ∈ L, ⟪n, y⟫ = hi + κ) ∧
      ⟪n, (∫ y in L, y) - ∫ x in K, x⟫ = κ * volume.real K := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  have hK' := hK.preimage (frame b)
  have hL' := hL.preimage (frame b)
  obtain ⟨κ, lo, hi, e1, e2, e3⟩ := profile_translate hK' hL' h0 h1 (V := volume.real K)
    (frame_real b K) ((frame_real b L).trans hV.symm)
    (by rw [← mix_preimage, frame_real]; exact hM)
  have fst_image : ∀ S : Set E3, Prod.fst '' (frame b ⁻¹' S) = (fun x => ⟪b 0, x⟫) '' S := by
    intro S
    conv_rhs => rw [← image_preimage_eq S (frame b).surjective, image_image]
    exact image_congr fun p _ => (inner_frame b p).symm
  rw [fst_image] at e1 e2
  have hle : lo ≤ hi := by
    obtain ⟨x, hx⟩ := hK.nonempty
    have : ⟪b 0, x⟫ ∈ Icc lo hi := e1 ▸ ⟨x, hx, rfl⟩
    exact this.1.trans this.2
  refine ⟨κ, hi, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact (e1 ▸ (⟨x, hx, rfl⟩ : ⟪b 0, x⟫ ∈ (fun x => ⟪b 0, x⟫) '' K) :
      ⟪b 0, x⟫ ∈ Icc lo hi).2
  · have : hi ∈ (fun x => ⟪b 0, x⟫) '' K := e1 ▸ right_mem_Icc.2 hle
    exact this
  · intro x hx; exact (e2 ▸ (⟨x, hx, rfl⟩ : ⟪b 0, x⟫ ∈ (fun x => ⟪b 0, x⟫) '' L) :
      ⟪b 0, x⟫ ∈ Icc (lo + κ) (hi + κ)).2
  · have : hi + κ ∈ (fun x => ⟪b 0, x⟫) '' L := e2 ▸ right_mem_Icc.2 (by linarith)
    exact this
  · -- first moments
    have mom : ∀ S : Set E3, IsCompact S →
        ⟪b 0, ∫ x in S, x⟫ = ∫ r, r * area (frame b ⁻¹' S) r := by
      intro S hS
      have hc : IsCompact (frame b ⁻¹' S) := (frame b).toHomeomorph.isCompact_preimage.2 hS
      have hin : IntegrableOn (fun x : E3 => x) S :=
        continuous_id.continuousOn.integrableOn_compact hS
      rw [← integral_inner (f := fun x : E3 => x) hin, ← first_moment hc,
        ← (frame_mp b).setIntegral_preimage_emb
          (frame b).toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      refine setIntegral_congr_fun hc.measurableSet fun p _ => ?_
      exact inner_frame b p
    rw [inner_sub_right, mom L hL.compact, mom K hK.compact]
    set A := area (frame b ⁻¹' K)
    set B := area (frame b ⁻¹' L)
    have hae : ∀ᵐ r, B (r + κ) = A r := by
      filter_upwards [Measure.ae_ne volume lo, Measure.ae_ne volume hi] with r hr1 hr2
      by_cases hr : r ∈ Ioo lo hi
      · exact e3 r hr
      · have hr' : r ∉ Icc lo hi := fun h =>
          hr ⟨lt_of_le_of_ne h.1 (Ne.symm hr1), lt_of_le_of_ne h.2 hr2⟩
        have z1 : A r = 0 := area_eq_zero (by rwa [fst_image, e1])
        have z2 : B (r + κ) = 0 := area_eq_zero (by
          rw [fst_image, e2]
          intro h; exact hr' ⟨by linarith [h.1], by linarith [h.2]⟩)
        rw [z1, z2]
    have s1 : ∫ r, r * B r = ∫ r, (r * A r + κ * A r) := by
      rw [← integral_add_right_eq_self (fun r => r * B r) κ]
      refine integral_congr_ae ?_
      filter_upwards [hae] with r hr
      rw [hr]; ring
    rw [s1, integral_add (integrable_mul_area hK'.compact)
      ((integrable_area hK'.compact).const_mul κ), integral_const_mul,
      integral_area hK'.compact, frame_real]
    ring

/-- Two bodies of the same volume whose Minkowski combination has no larger volume are
translates of each other. -/
theorem translate_of_volume {K L : Set E3} (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (hV : volume.real K = volume.real L)
    (hM : volume.real (mix t K L) ≤ volume.real K) : ∃ c : E3, L = c +ᵥ K := by
  have hVp : 0 < volume.real K := hK.real_pos volume
  set c : E3 := (volume.real K)⁻¹ • ((∫ y in L, y) - ∫ x in K, x) with hc
  have data : ∀ w : E3, w ≠ 0 → (∀ y ∈ L, ∃ x ∈ K, ⟪w, y - c⟫ ≤ ⟪w, x⟫) ∧
      (∀ x ∈ K, ∃ y ∈ L, ⟪w, x + c⟫ ≤ ⟪w, y⟫) := by
    intro w hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hn : ‖(‖w‖⁻¹ • w)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
    obtain ⟨κ, hi, d1, ⟨x0, hx0, d2⟩, d3, ⟨y0, hy0, d4⟩, d5⟩ := direction_data hK hL h0 h1 hV hM hn
    have hs : ∀ z : E3, ⟪w, z⟫ = ‖w‖ * ⟪‖w‖⁻¹ • w, z⟫ := by
      intro z; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw'.ne', one_mul]
    have hcκ : ⟪‖w‖⁻¹ • w, c⟫ = κ := by
      rw [hc, inner_smul_right, d5]; field_simp
    constructor
    · intro y hy
      refine ⟨x0, hx0, ?_⟩
      rw [hs, hs x0]
      refine mul_le_mul_of_nonneg_left ?_ hw'.le
      rw [inner_sub_right, hcκ, d2]; linarith [d3 y hy]
    · intro x hx
      refine ⟨y0, hy0, ?_⟩
      rw [hs, hs y0]
      refine mul_le_mul_of_nonneg_left ?_ hw'.le
      rw [inner_add_right, hcκ, d4]; linarith [d1 x hx]
  have sep : ∀ S : Set E3, Body S → ∀ z ∉ S, ∃ w : E3, w ≠ 0 ∧ ∀ x ∈ S, ⟪w, x⟫ < ⟪w, z⟫ := by
    intro S hS z hz
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hS.convex hS.compact.isClosed hz
    refine ⟨(InnerProductSpace.toDual ℝ E3).symm f, ?_, ?_⟩
    · intro h
      obtain ⟨x, hx⟩ := hS.nonempty
      have h3 : f = 0 := by simpa using h
      have := (hf x hx).trans hu
      simp [h3] at this
    · intro x hx
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      exact (hf x hx).trans hu
  refine ⟨c, Subset.antisymm ?_ ?_⟩
  · intro y hy
    by_contra hcon
    have : y - c ∉ K := fun h => hcon (mem_vadd_set.2 ⟨y - c, h, by simp⟩)
    obtain ⟨w, hw, hlt⟩ := sep K hK _ this
    obtain ⟨x, hx, hle⟩ := (data w hw).1 y hy
    exact absurd (hlt x hx) (not_lt.2 hle)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_vadd_set.1 hy
    by_contra hcon
    obtain ⟨w, hw, hlt⟩ := sep L hL _ hcon
    obtain ⟨z, hz, hle⟩ := (data w hw).2 x hx
    have h2 := hlt z hz
    rw [vadd_eq_add, add_comm] at h2
    exact absurd h2 (not_lt.2 hle)

end PlaneSections
end

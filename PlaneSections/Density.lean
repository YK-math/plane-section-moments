module

public import Mathlib
public import PlaneSections.Functional
public import PlaneSections.Polar

@[expose] public section

/-!
# Section moments of boxes through the law of a linear functional on a cube
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- The box with half side lengths `a`. -/
def box (a : Fin 3 → ℝ) : Set E3 := {x | ∀ i, |x i| ≤ a i}

/-- The cube. -/
def cube : Set E3 := box 1

theorem isCompact_box (a : Fin 3 → ℝ) : IsCompact (box a) := by
  have : box a = (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹'
      (univ.pi fun i => Icc (-(a i)) (a i)) := by
    ext x; simp only [box, abs_le, mem_ofPred_eq, mem_preimage, mem_pi, mem_univ, true_imp_iff, mem_Icc]
    rfl
  rw [this]
  exact (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun i => isCompact_Icc)

theorem convex_box (a : Fin 3 → ℝ) : Convex ℝ (box a) := by
  intro x hx y hy s t hs ht hst i
  have h1 := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 := mul_le_mul_of_nonneg_left (hy i) ht
  calc |(s • x + t • y) i| = |s * x i + t * y i| := by simp
    _ ≤ |s * x i| + |t * y i| := abs_add_le _ _
    _ = s * |x i| + t * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * a i + t * a i := add_le_add h1 h2
    _ = a i := by rw [← add_mul, hst, one_mul]

theorem body_box {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) : Body (box a) where
  convex := convex_box a
  compact := isCompact_box a
  int := by
    refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    have : ∀ i, ∀ᶠ x : E3 in 𝓝 0, |x i| ≤ a i := by
      intro i
      have hc : Continuous fun v : E3 => |v i| :=
        ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous).abs
      have := hc.tendsto 0
      simp only [PiLp.zero_apply, abs_zero] at this
      filter_upwards [this.eventually (Iio_mem_nhds (ha i))] with x hx using le_of_lt hx
    exact Filter.eventually_all.2 this

/-- The law of a linear functional on the cube. -/
noncomputable def nu (v : E3) : Measure ℝ := (volume.restrict cube).map fun x => ⟪v, x⟫

theorem measurable_inner_left (v : E3) : Measurable fun x : E3 => ⟪v, x⟫ :=
  (continuous_const.inner continuous_id).measurable

instance (v : E3) : IsFiniteMeasure (nu v) := by
  have : IsFiniteMeasure (volume.restrict cube : Measure E3) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_box 1).measure_lt_top⟩
  unfold nu; infer_instance

/-- The `q`-th moment of the density of `⟪v, ·⟫` on the cube. -/
noncomputable def dens (q : ℝ) (v : E3) : ℝ≥0∞ := ∫⁻ r, (nu v).rnDeriv volume r ^ q

theorem map_restrict_inner {K : Set E3} (hK : IsCompact K) {n : E3} (hn : ‖n‖ = 1) :
    (volume.restrict K).map (fun x => ⟪n, x⟫)
      = volume.withDensity fun r => ENNReal.ofReal (sectionArea K n r) := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  have hc : IsCompact (frame b ⁻¹' K) := (frame b).toHomeomorph.isCompact_preimage.2 hK
  ext s hs
  have hms := measurable_inner_left (b 0) hs
  rw [Measure.map_apply (measurable_inner_left _) hs, Measure.restrict_apply hms,
    withDensity_apply _ hs, ← frame_volume b, Measure.volume_eq_prod, Measure.prod_apply
      (((frame b).continuous.measurable) (hms.inter hK.measurableSet)), ← lintegral_indicator hs]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ s
  · rw [indicator_of_mem hr, sectionArea_frame, ofReal_area hc]
    congr 1
    ext p
    simp only [mem_preimage, mem_inter_iff, inner_frame, slice, mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
  · rw [indicator_of_notMem hr]
    convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
    ext p
    simp only [mem_preimage, mem_inter_iff, inner_frame, mem_empty_iff_false, iff_false]
    exact fun h => hr h.1

theorem measurable_section {K : Set E3} (hK : IsCompact K) {n : E3} (hn : ‖n‖ = 1) :
    Measurable (sectionArea K n) := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  have : sectionArea K (b 0) = area (frame b ⁻¹' K) := funext fun r => sectionArea_frame b K r
  rw [this]
  exact measurable_area ((frame b).toHomeomorph.isCompact_preimage.2 hK)

theorem dirMoment_eq {K : Set E3} (hK : IsCompact K) {n : E3} (hn : ‖n‖ = 1) {q : ℝ} (hq : 0 ≤ q) :
    dirMoment q K n
      = ∫⁻ r, ((volume.restrict K).map fun x => ⟪n, x⟫).rnDeriv volume r ^ q := by
  rw [map_restrict_inner hK hn]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity volume (measurable_section hK hn).ennreal_ofReal]
    with r hr
  rw [hr, ENNReal.ofReal_rpow_of_nonneg (sectionArea_nonneg _ _ _) hq]

/-- Coordinatewise multiplication. -/
noncomputable def dg (a : Fin 3 → ℝ) : E3 →ₗ[ℝ] E3 where
  toFun v := WithLp.toLp 2 fun i => a i * v i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp; ring

@[simp] theorem dg_apply (a : Fin 3 → ℝ) (v : E3) (i : Fin 3) : dg a v i = a i * v i := rfl

theorem det_dg (a : Fin 3 → ℝ) : LinearMap.det (dg a) = a 0 * a 1 * a 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  have : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (dg a) = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [this, Matrix.det_diagonal, Fin.prod_univ_three]

theorem inner_dg (a : Fin 3 → ℝ) (n x : E3) : ⟪n, dg a x⟫ = ⟪dg a n, x⟫ := by
  simp only [PiLp.inner_apply, dg_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dg_image {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) : dg a '' cube = box a := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩ i
    have := hy i
    rw [dg_apply, abs_mul, abs_of_pos (ha i)]
    simpa using mul_le_mul_of_nonneg_left this (ha i).le
  · intro hx
    refine ⟨dg (fun i => (a i)⁻¹) x, fun i => ?_, ?_⟩
    · rw [dg_apply, abs_mul, abs_of_pos (inv_pos.2 (ha i)), inv_mul_le_iff₀ (ha i)]
      simpa using hx i
    · ext i; simp [mul_inv_cancel_left₀ (ha i).ne']

theorem map_box {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (n : E3) :
    (volume.restrict (box a)).map (fun x => ⟪n, x⟫)
      = ENNReal.ofReal (a 0 * a 1 * a 2) • nu (dg a n) := by
  have hp : 0 < a 0 * a 1 * a 2 := mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)
  ext s hs
  rw [Measure.map_apply (measurable_inner_left _) hs,
    Measure.restrict_apply (measurable_inner_left _ hs), smul_apply, nu,
    Measure.map_apply (measurable_inner_left _) hs,
    Measure.restrict_apply (measurable_inner_left _ hs)]
  have : (fun x => ⟪n, x⟫) ⁻¹' s ∩ box a = dg a '' ((fun x => ⟪dg a n, x⟫) ⁻¹' s ∩ cube) := by
    rw [← dg_image ha]
    ext x; constructor
    · rintro ⟨h1, y, hy, rfl⟩
      exact ⟨y, ⟨by simpa only [mem_preimage, inner_dg] using h1, hy⟩, rfl⟩
    · rintro ⟨y, ⟨h1, hy⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, inner_dg] using h1, y, hy, rfl⟩
  rw [this, Measure.addHaar_image_linearMap, det_dg, abs_of_pos hp]; rfl

theorem dirMoment_box {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) {n : E3} (hn : ‖n‖ = 1) {q : ℝ}
    (hq : 0 ≤ q) :
    dirMoment q (box a) n = ENNReal.ofReal (a 0 * a 1 * a 2) ^ q * dens q (dg a n) := by
  rw [dirMoment_eq (isCompact_box a) hn hq, map_box ha n, dens,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top (nu (dg a n)) volume
    (ENNReal.ofReal_ne_top (r := a 0 * a 1 * a 2))] with r hr
  rw [hr, Pi.smul_apply, smul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ hq]

theorem dens_unit {n : E3} (hn : ‖n‖ = 1) {q : ℝ} (hq : 0 ≤ q) : dens q n = dirMoment q cube n := by
  have := dirMoment_box (a := 1) (fun i => by simp) hn hq
  have e : dg 1 n = n := by ext i; simp
  rw [e] at this
  simpa [cube] using this.symm

theorem dirMoment_smul {K : Set E3} (hK : IsCompact K) {n : E3} (hn : ‖n‖ = 1) (q : ℝ) {s : ℝ}
    (hs : 0 < s) : dirMoment q (s • K) n = ENNReal.ofReal (s ^ (1 + 2 * q)) * dirMoment q K n := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  rw [dirMoment_frame, dirMoment_frame,
    ← moment_smul (S := frame b ⁻¹' K) ((frame b).toHomeomorph.isCompact_preimage.2 hK) hs]
  congr 1
  ext p
  simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hs.ne', map_smul]

theorem dens_pos_smul {n : E3} (hn : ‖n‖ = 1) {q : ℝ} (hq : 0 ≤ q) {r : ℝ} (hr : 0 < r) :
    dens q (r • n) = ENNReal.ofReal (r ^ (1 - q)) * dens q n := by
  have h1 := dirMoment_box (a := fun _ => r) (fun _ => hr) hn hq
  have e : dg (fun _ => r) n = r • n := by ext i; simp
  have e2 : box (fun _ => r) = r • cube := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    simp only [cube, box, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hr, Pi.one_apply, inv_mul_le_iff₀ hr, mul_one]
  rw [e, e2, dirMoment_smul (K := cube) (isCompact_box 1) hn q hr, ← dens_unit hn hq,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq] at h1
  have hp : 0 < (r * r * r) ^ q := by positivity
  have h2 : ENNReal.ofReal (r ^ (1 - q)) * dens q n
      = ENNReal.ofReal ((r * r * r) ^ q)⁻¹ * (ENNReal.ofReal (r ^ (1 + 2 * q)) * dens q n) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [show r * r * r = r ^ (3:ℝ) by norm_cast; ring, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le,
      ← Real.rpow_add hr]
    congr 1; ring
  rw [h2, h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hp.ne']
  simp

theorem nu_isometry (S : E3 ≃ₗᵢ[ℝ] E3) (hS : ∀ x, S x ∈ cube ↔ x ∈ cube) (v : E3) :
    nu (S v) = nu v := by
  ext s hs
  simp only [nu]
  rw [Measure.map_apply (measurable_inner_left _) hs,
    Measure.restrict_apply (measurable_inner_left _ hs),
    Measure.map_apply (measurable_inner_left _) hs,
    Measure.restrict_apply (measurable_inner_left _ hs),
    ← S.measurePreserving.measure_preimage_equiv (f := S.toMeasurableEquiv)]
  congr 1
  ext x
  change (⟪S v, S x⟫ ∈ s ∧ S x ∈ cube) ↔ (⟪v, x⟫ ∈ s ∧ x ∈ cube)
  rw [S.inner_map_map, hS]

theorem dens_neg (q : ℝ) (v : E3) : dens q (-v) = dens q v := by
  have := nu_isometry (LinearIsometryEquiv.neg ℝ) (fun x => by simp [cube, box]) v
  rw [dens, dens, ← this]; rfl

theorem dens_smul {q : ℝ} (hq : 0 ≤ q) {v : E3} (hv : v ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    dens q (r • v) = ENNReal.ofReal (|r| ^ (1 - q)) * dens q v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have key : ∀ s : ℝ, 0 < s → dens q (s • v) = ENNReal.ofReal (s ^ (1 - q)) * dens q v := by
    intro s hs
    have h1 := dens_pos_smul hu hq (mul_pos hs hn)
    have h2 := dens_pos_smul hu hq hn
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one] at h1
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h2
    rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hs.le hn.le]
  rcases hr.lt_or_gt with h | h
  · have := key (-r) (by linarith)
    rw [neg_smul, dens_neg] at this
    rw [abs_of_neg h, this]
  · rw [abs_of_pos h, key r h]

theorem measurable_dens {q : ℝ} (hq : 0 ≤ q) : Measurable (dens q) := by
  refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton (0:E3)) ?_ ?_
  · have : ({0} : Set E3).domRestrict (dens q) = fun _ => dens q 0 := by
      ext ⟨x, hx⟩
      rw [mem_singleton_iff] at hx
      simp [Set.domRestrict, hx]
    rw [this]; exact measurable_const
  · have h1 : Measurable fun v : ({0}ᶜ : Set E3) =>
        ENNReal.ofReal (‖(v : E3)‖ ^ (1 - q)) * dirMoment q cube (homeomorphUnitSphereProd E3 v).1 := by
      refine Measurable.mul ?_ ?_
      · exact ((measurable_norm.comp measurable_subtypeVal).pow_const _).ennreal_ofReal
      · exact (measurable_dirMoment (isCompact_box 1).measurableSet q).comp
          (measurable_fst.comp (homeomorphUnitSphereProd E3).measurable)
    convert h1 using 1
    ext v
    have hv : (v : E3) ≠ 0 := v.2
    have hn : 0 < ‖(v : E3)‖ := norm_pos_iff.2 hv
    have e : ((homeomorphUnitSphereProd E3 v).1 : E3) = ‖(v : E3)‖⁻¹ • (v : E3) := by simp
    have hu : ‖‖(v : E3)‖⁻¹ • (v : E3)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    rw [e, ← dens_unit hu hq, ← dens_pos_smul hu hq hn, smul_smul, mul_inv_cancel₀ hn.ne',
      one_smul]
    rfl

end PlaneSections
end

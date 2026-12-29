module

public import Mathlib
public import PlaneSections.VolumeEq
public import PlaneSections.Chord

@[expose] public section

/-!
# Moments of section areas averaged over directions
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

variable {S T : Set (ℝ × (ℝ × ℝ))} {q : ℝ}

theorem area_mono (hT : IsCompact T) (h : S ⊆ T) (r : ℝ) : area S r ≤ area T r :=
  measureReal_mono (fun _ hp => h hp) (isCompact_slice hT r).measure_lt_top.ne

theorem moment_mono (hq : 0 ≤ q) (hT : IsCompact T) (h : S ⊆ T) : moment q S ≤ moment q T :=
  lintegral_mono fun r => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (area_nonneg S r) (area_mono hT h r) hq)

theorem area_vadd (c : ℝ × (ℝ × ℝ)) (r : ℝ) : area (c +ᵥ S) r = area S (r - c.1) := by
  have : slice (c +ᵥ S) r = c.2 +ᵥ slice S (r - c.1) := by
    ext p
    simp only [slice, mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have : -c + (r, p) = (r - c.1, -c.2 + p) := by ext <;> simp; ring
    rw [this]
  rw [area, area, Measure.real, Measure.real, this, measure_vadd]

theorem moment_vadd (c : ℝ × (ℝ × ℝ)) : moment q (c +ᵥ S) = moment q S := by
  simp only [moment, area_vadd]
  exact lintegral_sub_right_eq_self (fun r => ENNReal.ofReal (area S r ^ q)) c.1

theorem area_smul {s : ℝ} (hs : 0 < s) (r : ℝ) : area (s • S) r = s ^ 2 * area S (s⁻¹ * r) := by
  have : slice (s • S) r = s • slice S (s⁻¹ * r) := by
    ext p
    simp only [slice, mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    rfl
  rw [area, area, Measure.real, Measure.real, this, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (by positivity)]
  simp

theorem moment_smul (hS : IsCompact S) {s : ℝ} (hs : 0 < s) :
    moment q (s • S) = ENNReal.ofReal (s ^ (1 + 2 * q)) * moment q S := by
  have hm : Measurable fun r => ENNReal.ofReal (area S r ^ q) :=
    ((measurable_area hS).pow_const q).ennreal_ofReal
  have h1 : ∀ r, ENNReal.ofReal (area (s • S) r ^ q)
      = ENNReal.ofReal (s ^ (2 * q)) * ENNReal.ofReal (area S (s⁻¹ * r) ^ q) := by
    intro r
    rw [area_smul hs, Real.mul_rpow (by positivity) (area_nonneg _ _),
      ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num
  simp only [moment, h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h2 : ∫⁻ r, ENNReal.ofReal (area S (s⁻¹ * r) ^ q)
      = ENNReal.ofReal s * ∫⁻ r, ENNReal.ofReal (area S r ^ q) := by
    have := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_mul (s⁻¹))
    rw [Real.map_volume_mul_left (inv_ne_zero hs.ne'), lintegral_smul_measure, inv_inv,
      abs_of_pos hs] at this
    rw [← this]; rfl
  rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [add_comm, Real.rpow_add hs, Real.rpow_one]

theorem moment_lt_top (hq : 0 < q) (hS : IsCompact S) : moment q S < ∞ := by
  have c1 : IsCompact (Prod.fst '' S) := hS.image continuous_fst
  have c2 : IsCompact (Prod.snd '' S) := hS.image continuous_snd
  have hle : ∀ r, ENNReal.ofReal (area S r ^ q)
      ≤ (Prod.fst '' S).indicator (fun _ => ENNReal.ofReal (volume.real (Prod.snd '' S) ^ q)) r := by
    intro r
    by_cases hr : r ∈ Prod.fst '' S
    · rw [indicator_of_mem hr]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (area_nonneg _ _) ?_ hq.le)
      exact measureReal_mono (fun p hp => ⟨(r, p), hp, rfl⟩) c2.measure_lt_top.ne
    · rw [indicator_of_notMem hr, area_eq_zero hr, Real.zero_rpow hq.ne']; simp
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_indicator c1.measurableSet, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top c1.measure_lt_top

theorem moment_pos (hS : Body S) : 0 < moment q S := by
  obtain ⟨lo, hi, hlh, -, -, hp, -, -⟩ := hS.profile
  have hm : Measurable fun r => ENNReal.ofReal (area S r ^ q) :=
    ((measurable_area hS.compact).pow_const q).ennreal_ofReal
  rw [moment, lintegral_pos_iff_support hm]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo lo hi) fun r hr => ?_)
  · simpa using hlh
  · have := hp r hr
    rw [Function.mem_support]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- The `q`-th moment of the section areas orthogonal to `n`. -/
noncomputable def dirMoment (q : ℝ) (K : Set E3) (n : E3) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (sectionArea K n r ^ q)

theorem dirMoment_frame (q : ℝ) (K : Set E3) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    dirMoment q K (b 0) = moment q (frame b ⁻¹' K) := by
  simp only [dirMoment, moment, sectionArea_frame]

theorem exists_frame (n : sphere (0 : E3) 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = (n : E3) := exists_basis (by simp)

theorem measurable_dirMoment {K : Set E3} (hK : MeasurableSet K) (q : ℝ) :
    Measurable fun n : sphere (0 : E3) 1 => dirMoment q K n :=
  Measurable.lintegral_prod_right'
    (f := fun p : sphere (0 : E3) 1 × ℝ => ENNReal.ofReal (sectionArea K p.1 p.2 ^ q))
    ((measurable_sectionArea hK).pow_const q).ennreal_ofReal

/-- Moments are bounded uniformly in the direction. -/
theorem dirMoment_bound (hq : 0 < q) {K : Set E3} (hK : IsCompact K) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ n : sphere (0 : E3) 1, dirMoment q K n ≤ M := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set B : Set (ℝ × (ℝ × ℝ)) := Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
  have hB : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine ⟨moment q B, (moment_lt_top hq hB).ne, fun n => ?_⟩
  obtain ⟨b, hb⟩ := exists_frame n
  rw [← hb, dirMoment_frame]
  refine moment_mono hq.le hB fun p hp => ?_
  have h' := fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have hn := hR _ hp
  have hi : ∀ i, |⟪b i, frame b p⟫| ≤ R := fun i => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]; exact hn
  have h1 : ⟪b 1, frame b p⟫ = p.2.1 := by
    simp [frame_apply, inner_add_right, inner_smul_right, h']
  have h2 : ⟪b 2, frame b p⟫ = p.2.2 := by
    simp [frame_apply, inner_add_right, inner_smul_right, h']
  exact ⟨abs_le.1 (inner_frame b p ▸ hi 0), abs_le.1 (h1 ▸ hi 1), abs_le.1 (h2 ▸ hi 2)⟩

variable (μ : Measure (sphere (0 : E3) 1))

/-- The directional average of the `q`-th moments, valued in `[0, ∞]`. -/
noncomputable def avgE (q : ℝ) (K : Set E3) : ℝ≥0∞ := ∫⁻ n, dirMoment q K n ∂μ

/-- The integral over the unit normals of the `q`-th moments of the section areas:
`∫ (∫ |K ∩ {x : ⟪n, x⟫ = r}| ^ q dr) dμ(n)`. The measure `μ` need not be normalized. -/
noncomputable def avgMoment (q : ℝ) (K : Set E3) : ℝ :=
  ∫ n : sphere (0 : E3) 1, (∫ r : ℝ, sectionArea K n r ^ q) ∂μ

variable {μ} [IsFiniteMeasure μ] {K L : Set E3}

theorem avgE_ne_top (hq : 0 < q) (hK : IsCompact K) : avgE μ q K ≠ ∞ := by
  obtain ⟨M, hM, hle⟩ := dirMoment_bound hq hK
  refine ((lintegral_mono hle).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hM.lt_top (measure_lt_top _ _)

omit [IsFiniteMeasure μ] in
theorem avgMoment_eq (hq : 0 < q) (hK : IsCompact K) : avgMoment μ q K = (avgE μ q K).toReal := by
  have h1 : ∀ n : sphere (0 : E3) 1, ∫ r : ℝ, sectionArea K n r ^ q = (dirMoment q K n).toReal := by
    intro n
    have hm : Measurable fun r => sectionArea K n r ^ q :=
      ((measurable_sectionArea hK.measurableSet).comp
        (measurable_const.prodMk measurable_id : Measurable fun r : ℝ => (n, r))).pow_const q
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun r => Real.rpow_nonneg (sectionArea_nonneg _ _ _) _)
      hm.aestronglyMeasurable]
    rfl
  simp only [avgMoment, h1]
  have hm := measurable_dirMoment hK.measurableSet q
  obtain ⟨M, hM, hle⟩ := dirMoment_bound hq hK
  exact integral_toReal hm.aemeasurable
    (Filter.Eventually.of_forall fun n => (hle n).trans_lt hM.lt_top)

/-- Everything except the midpoint inequality is automatic. -/
theorem admissible_of_mid (hq : 0 < q) (hμ : μ ≠ 0)
    (mid : ∀ {K L : Set E3}, Body K → Body L → volume.real K = volume.real L →
      (avgE μ q K + avgE μ q L) / 2 ≤ avgE μ q (mix (1/2) K L))
    (mid_lt : ∀ {K L : Set E3}, Body K → Body L → volume.real K = volume.real L →
      volume.real K < volume.real (mix (1/2) K L) →
      (avgE μ q K + avgE μ q L) / 2 < avgE μ q (mix (1/2) K L)) :
    Admissible (avgMoment μ q) (1 + 2 * q) where
  one_le := by linarith
  pos := by
    intro K hK
    rw [avgMoment_eq hq hK.compact]
    refine ENNReal.toReal_pos ?_ (avgE_ne_top hq hK.compact)
    have hm := measurable_dirMoment hK.compact.measurableSet q
    intro h0
    rw [avgE, lintegral_eq_zero_iff hm] at h0
    apply hμ
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h0] with n hn
    obtain ⟨b, hb⟩ := exists_frame n
    rw [← hb, dirMoment_frame] at hn
    exact (moment_pos (hK.preimage (frame b))).ne' hn
  mono := by
    intro K L hK hL h
    rw [avgMoment_eq hq hK.compact, avgMoment_eq hq hL.compact]
    refine ENNReal.toReal_mono (avgE_ne_top hq hL.compact) (lintegral_mono fun n => ?_)
    obtain ⟨b, hb⟩ := exists_frame n
    rw [← hb, dirMoment_frame, dirMoment_frame]
    exact moment_mono hq.le (hL.preimage (frame b)).compact (preimage_mono h)
  smul := by
    intro K s hK hs
    rw [avgMoment_eq hq hK.compact, avgMoment_eq hq (hK.smul hs).compact,
      ← ENNReal.toReal_ofReal (show 0 ≤ s ^ (1 + 2 * q) by positivity), ← ENNReal.toReal_mul]
    congr 1
    rw [avgE, avgE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun n => ?_
    obtain ⟨b, hb⟩ := exists_frame n
    rw [← hb, dirMoment_frame, dirMoment_frame, ← moment_smul (hK.preimage (frame b)).compact hs]
    congr 1
    ext p
    simp only [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hs.ne', map_smul]
  vadd := by
    intro K c hK
    rw [avgMoment_eq hq hK.compact, avgMoment_eq hq (hK.vadd c).compact]
    congr 1
    refine lintegral_congr fun n => ?_
    obtain ⟨b, hb⟩ := exists_frame n
    rw [← hb, dirMoment_frame, dirMoment_frame, ← moment_vadd (S := frame b ⁻¹' K) ((frame b).symm c)]
    congr 1
    ext p
    simp only [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, map_add, map_neg,
      ContinuousLinearEquiv.apply_symm_apply]
  mid := by
    intro K L hK hL hV
    have hM := hK.mix hL (t := 1/2) (by norm_num) (by norm_num)
    rw [avgMoment_eq hq hK.compact, avgMoment_eq hq hL.compact, avgMoment_eq hq hM.compact,
      ← ENNReal.toReal_add (avgE_ne_top hq hK.compact) (avgE_ne_top hq hL.compact),
      show (2:ℝ) = (2:ℝ≥0∞).toReal by simp, ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono (avgE_ne_top hq hM.compact) (mid hK hL hV)
  mid_lt := by
    intro K L hK hL hV hnot
    have hM := hK.mix hL (t := 1/2) (by norm_num) (by norm_num)
    rw [avgMoment_eq hq hK.compact, avgMoment_eq hq hL.compact, avgMoment_eq hq hM.compact,
      ← ENNReal.toReal_add (avgE_ne_top hq hK.compact) (avgE_ne_top hq hL.compact),
      show (2:ℝ) = (2:ℝ≥0∞).toReal by simp, ← ENNReal.toReal_div]
    refine ENNReal.toReal_strict_mono (avgE_ne_top hq hM.compact) (mid_lt hK hL hV ?_)
    by_contra hle
    exact hnot (translate_of_volume hK hL (by norm_num) (by norm_num) hV (not_lt.1 hle))

/-- The equal volume midpoint inequality for `0 < q ≤ 5/2`, for any distribution of directions. -/
theorem admissible_low (hμ : μ ≠ 0) (hq : 0 < q) (hq' : q ≤ 5 / 2) :
    Admissible (avgMoment μ q) (1 + 2 * q) := by
  have key : ∀ {K L : Set E3}, Body K → Body L → volume.real K = volume.real L →
      ∀ n : sphere (0 : E3) 1,
      (dirMoment q K n + dirMoment q L n) / 2 ≤ dirMoment q (mix (1/2) K L) n ∧
      (volume.real K < volume.real (mix (1/2) K L) →
        (dirMoment q K n + dirMoment q L n) / 2 < dirMoment q (mix (1/2) K L) n) := by
    intro K L hK hL hV n
    obtain ⟨b, hb⟩ := exists_frame n
    have hK' := hK.preimage (frame b)
    have hL' := hL.preimage (frame b)
    have := moment_mid hK' hL' (V := volume.real K) hq hq' (frame_real b K)
      ((frame_real b L).trans hV.symm)
    rw [← mix_preimage, frame_real] at this
    rw [← hb]
    simp only [dirMoment_frame]
    exact ⟨this.1, fun h => this.2 h (moment_lt_top hq hK'.compact).ne
      (moment_lt_top hq hL'.compact).ne⟩
  have hsum : ∀ {K L : Set E3}, Body K → Body L → (avgE μ q K + avgE μ q L) / 2
      = ∫⁻ n, (dirMoment q K n + dirMoment q L n) / 2 ∂μ := by
    intro K L hK hL
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp),
      lintegral_add_left (measurable_dirMoment hK.compact.measurableSet q)]
    rfl
  refine admissible_of_mid hq hμ ?_ ?_
  · intro K L hK hL hV
    rw [hsum hK hL]
    exact lintegral_mono fun n => (key hK hL hV n).1
  · intro K L hK hL hV hgt
    have hfin : (avgE μ q K + avgE μ q L) / 2 ≠ ∞ := ENNReal.div_ne_top
      (ENNReal.add_ne_top.2 ⟨avgE_ne_top hq hK.compact, avgE_ne_top hq hL.compact⟩) two_ne_zero
    rw [hsum hK hL] at hfin ⊢
    exact lintegral_strict_mono hμ (measurable_dirMoment
      (hK.mix hL (by norm_num) (by norm_num)).compact.measurableSet q).aemeasurable hfin
      (Filter.Eventually.of_forall fun n => (key hK hL hV n).2 hgt)

end PlaneSections
end

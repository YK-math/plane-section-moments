module

public import Mathlib
public import PlaneSections.Density

@[expose] public section

/-!
# The moment `dens q (x, 1, z)` decreases in `|z|`
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- A planar slab section of the square. -/
def slab (I : Set ℝ) (l c : ℝ) : Set (ℝ × ℝ) :=
  {w | |w.1| ≤ 1 ∧ |w.2| ≤ 1 ∧ l * w.1 + w.2 + c ∈ I}

theorem isCompact_slab {I : Set ℝ} (hI : IsClosed I) (l c : ℝ) : IsCompact (slab I l c) := by
  have : slab I l c = (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ∩ (fun w : ℝ × ℝ => l * w.1 + w.2 + c) ⁻¹' I := by
    ext w; simp only [slab, abs_le, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc, mem_preimage]; tauto
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (hI.preimage (by fun_prop))

theorem slab_neg {I : Set ℝ} (hs : ∀ x ∈ I, -x ∈ I) (l c : ℝ) :
    volume (slab I l (-c)) = volume (slab I l c) := by
  have : slab I l (-c) = Neg.neg ⁻¹' slab I l c := by
    ext w
    simp only [slab, mem_ofPred_eq, mem_preimage, Prod.fst_neg, Prod.snd_neg, abs_neg]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · convert hs _ h using 1; ring
    · convert hs _ h using 1; ring
  rw [this]
  exact (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).measure_preimage_equiv
    (f := MeasurableEquiv.neg _) _

/-- Anderson's inequality for slab sections of the square. -/
theorem slab_anti {I : Set ℝ} (hI : IsClosed I) (hc : Convex ℝ I) (hs : ∀ x ∈ I, -x ∈ I) (l : ℝ)
    {c c' : ℝ} (h : |c| ≤ |c'|) : volume (slab I l c') ≤ volume (slab I l c) := by
  have fin := fun d => ((isCompact_slab hI l d).measure_lt_top (μ := volume)).ne
  by_contra hcon
  rw [not_le, ← ENNReal.toReal_lt_toReal (fin _) (fin _)] at hcon
  have hc0 : c' ≠ 0 := by
    rintro rfl
    have : c = 0 := abs_eq_zero.1 (le_antisymm (by simpa using h) (abs_nonneg _))
    subst this; exact lt_irrefl _ hcon
  have h2 : volume.real (slab I l c) < volume.real (slab I l (-c')) := by
    rw [Measure.real, Measure.real, slab_neg hs]; exact hcon
  have hk : |c / c'| ≤ 1 := by rw [abs_div]; exact div_le_one_of_le₀ h (abs_nonneg _)
  rw [abs_le] at hk
  have hne : ∀ d, volume.real (slab I l c) < volume.real (slab I l d) → (slab I l d).Nonempty := by
    intro d hd
    rw [← ne_empty_iff_nonempty]; intro h0
    rw [h0] at hd; simp at hd; exact absurd hd (not_lt.2 measureReal_nonneg)
  have key := bm_min (volume : Measure (ℝ × ℝ)) (by simp) (isCompact_slab hI l c')
    (isCompact_slab hI l (-c')) (hne _ hcon) (hne _ h2) (t := (1 - c / c') / 2)
    (by linarith) (by linarith) measureReal_nonneg hcon h2
  refine absurd key (not_lt.2 (measureReal_mono ?_ (fin _)))
  intro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mix_iff.1 hw
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  set t := (1 - c / c') / 2 with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have ht1 : 0 ≤ 1 - t := by rw [ht]; linarith
  have gen : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |(1 - t) * a + t * b| ≤ 1 := by
    intro a b ha hb
    rw [abs_le] at *
    constructor <;> nlinarith
  refine ⟨gen _ _ x1 y1, gen _ _ x2 y2, ?_⟩
  have := hc x3 y3 ht1 ht0 (by ring)
  convert this using 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have : c = (1 - 2 * t) * c' := by rw [ht]; field_simp; ring
  rw [this]; ring

/-- The law of the linear functional through planar slabs. -/
theorem nu_vec {I : Set ℝ} (hI : MeasurableSet I) (l z : ℝ) :
    nu (vec l 1 z) I = ∫⁻ y in Icc (-1:ℝ) 1, volume (slab I l (z * y)) := by
  let b : OrthonormalBasis (Fin 3) ℝ E3 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finRotate 3)
  have b0 : b 0 = EuclideanSpace.single 2 1 := by
    simp only [b, OrthonormalBasis.reindex_apply]
    rw [show (finRotate 3).symm 0 = 2 by decide]; simp
  have b1 : b 1 = EuclideanSpace.single 0 1 := by
    simp only [b, OrthonormalBasis.reindex_apply]
    rw [show (finRotate 3).symm 1 = 0 by decide]; simp
  have b2 : b 2 = EuclideanSpace.single 1 1 := by
    simp only [b, OrthonormalBasis.reindex_apply]
    rw [show (finRotate 3).symm 2 = 1 by decide]; simp
  have hb : ∀ p : ℝ × (ℝ × ℝ), frame b p = vec p.2.1 p.2.2 p.1 := by
    intro p
    rw [frame_apply, b0, b1, b2]
    ext i; fin_cases i <;> simp
  have hms := measurable_inner_left (vec l 1 z) hI
  rw [nu, Measure.map_apply (measurable_inner_left _) hI, Measure.restrict_apply hms,
    ← frame_volume b, Measure.volume_eq_prod, Measure.prod_apply
      (((frame b).continuous.measurable) (hms.inter (show MeasurableSet cube from (isCompact_box 1).measurableSet))),
    ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun y => ?_
  have hin : ∀ p : ℝ × ℝ, ⟪vec l 1 z, vec p.1 p.2 y⟫ = l * p.1 + p.2 + z * y := by
    intro p; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hcu : ∀ p : ℝ × ℝ, vec p.1 p.2 y ∈ cube ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 ∧ |y| ≤ 1 := by
    intro p; simp [cube, box, Fin.forall_fin_succ]
  by_cases hy : y ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem hy]
    congr 1
    ext p
    simp only [mem_preimage, mem_inter_iff, hb, hin, hcu, slab, mem_ofPred_eq]
    have := abs_le.2 hy
    tauto
  · rw [indicator_of_notMem hy]
    convert measure_empty (μ := (volume : Measure (ℝ × ℝ)))
    ext p
    simp only [mem_preimage, mem_inter_iff, hb, hcu, mem_empty_iff_false, iff_false]
    exact fun h => hy (abs_le.1 h.2.2.2)

theorem vec_ne_zero (l z : ℝ) : vec l 1 z ≠ 0 := by
  intro h; have := congrArg (fun v : E3 => v 1) h; simp at this

/-- The density of `⟪v, ·⟫` on the cube, with all its regularity. -/
theorem exists_density {v : E3} (hv : v ≠ 0) : ∃ p : ℝ → ℝ, Measurable p ∧ (∀ r, 0 ≤ p r) ∧
    nu v = volume.withDensity (fun r => ENNReal.ofReal (p r)) ∧ (∀ r, p (-r) = p r) ∧
    ∀ z, 0 ≤ z → Convex ℝ {r | z < p r} := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  set c := ‖v‖
  set n := c⁻¹ • v with hndef
  have hcn : c • n = v := by rw [hndef, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hcub : IsCompact cube := isCompact_box 1
  have hms := measurable_section hcub hu
  have hmc : Measurable fun r : ℝ => c⁻¹ * r := measurable_const_mul _
  refine ⟨fun r => c⁻¹ * sectionArea cube n (c⁻¹ * r), (hms.comp hmc).const_mul _,
    fun r => mul_nonneg (inv_nonneg.2 hn.le) (sectionArea_nonneg _ _ _), ?_, ?_, ?_⟩
  · ext s hs
    have hset : (fun x : E3 => ⟪v, x⟫) ⁻¹' s = (fun x : E3 => ⟪n, x⟫) ⁻¹' ((fun r => c * r) ⁻¹' s) := by
      ext x
      simp only [mem_preimage]
      rw [show c * ⟪n, x⟫ = ⟪v, x⟫ from (real_inner_smul_left n x c).symm.trans (by rw [hcn])]
    have hs' : MeasurableSet ((fun r : ℝ => c * r) ⁻¹' s) := measurable_const_mul c hs
    rw [nu, Measure.map_apply (measurable_inner_left _) hs, hset,
      ← Measure.map_apply (measurable_inner_left _) hs', map_restrict_inner hcub hu,
      withDensity_apply _ hs', withDensity_apply _ hs, ← lintegral_indicator hs',
      ← lintegral_indicator hs]
    have hmg : Measurable (s.indicator fun r => ENNReal.ofReal (c⁻¹ * sectionArea cube n (c⁻¹ * r))) :=
      ((hms.comp hmc).const_mul _).ennreal_ofReal.indicator hs
    have h1 := lintegral_scale hmg hn
    have h2 : ∀ r, ENNReal.ofReal c * s.indicator
        (fun r => ENNReal.ofReal (c⁻¹ * sectionArea cube n (c⁻¹ * r))) (c * r)
        = ((fun r => c * r) ⁻¹' s).indicator (fun r => ENNReal.ofReal (sectionArea cube n r)) r := by
      intro r
      by_cases hr : c * r ∈ s
      · rw [indicator_of_mem hr, indicator_of_mem (by exact hr), ← ENNReal.ofReal_mul hn.le,
          ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn.ne', inv_mul_cancel₀ hn.ne', one_mul, one_mul]
      · rw [indicator_of_notMem hr, indicator_of_notMem (by exact hr), mul_zero]
    simp only [← h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc, ← ENNReal.ofReal_mul hn.le,
      mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]
  · intro r
    beta_reduce
    congr 1
    obtain ⟨b, hb⟩ := exists_basis hu
    rw [← hb, sectionArea_frame, sectionArea_frame, area, area, Measure.real, Measure.real]
    congr 1
    have : slice (frame b ⁻¹' cube) (c⁻¹ * -r) = Neg.neg ⁻¹' slice (frame b ⁻¹' cube) (c⁻¹ * r) := by
      ext p
      simp only [slice, mem_ofPred_eq, mem_preimage]
      have : ((c⁻¹ * -r, p) : ℝ × (ℝ × ℝ)) = -(c⁻¹ * r, -p) := by simp
      rw [this, map_neg]
      simp [cube, box]
    rw [this]
    exact (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).measure_preimage_equiv
      (f := MeasurableEquiv.neg _) _
  · intro z hz x hx y hy a d ha hd had
    obtain ⟨b, hb⟩ := exists_basis hu
    have hB : Body (frame b ⁻¹' cube) := (body_box (a := 1) fun i => by simp).preimage (frame b)
    have conv : ∀ r, z < c⁻¹ * sectionArea cube n (c⁻¹ * r) ↔ c * z < area (frame b ⁻¹' cube) (c⁻¹ * r) := by
      intro r; rw [← hb, sectionArea_frame, lt_inv_mul_iff₀ hn]
    simp only [mem_ofPred_eq, conv] at hx hy ⊢
    have hcz : 0 ≤ c * z := mul_nonneg hn.le hz
    have hne : ∀ r, c * z < area (frame b ⁻¹' cube) r → (slice (frame b ⁻¹' cube) r).Nonempty := by
      intro r hr
      rw [← ne_empty_iff_nonempty]; intro h0
      rw [area, h0] at hr; simp at hr; exact absurd hr (not_lt.2 hcz)
    have key := bm_min (volume : Measure (ℝ × ℝ)) (by simp) (isCompact_slice hB.compact _)
      (isCompact_slice hB.compact _) (hne _ hx) (hne _ hy) hd (by linarith) hcz hx hy
    refine key.trans_le (measureReal_mono ?_ (isCompact_slice hB.compact _).measure_lt_top.ne)
    intro p hp
    obtain ⟨u, hu', w, hw, rfl⟩ := mem_mix_iff.1 hp
    have := hB.convex hu' hw ha hd had
    have e1 : 1 - d = a := by linarith
    rw [e1]
    simp only [slice, mem_ofPred_eq]
    convert this using 1
    ext <;> simp; ring

/-- The law of the functional is more concentrated when the third coefficient is smaller. -/
theorem nu_mono {I : Set ℝ} (hc : Convex ℝ I) (hs : ∀ x ∈ I, -x ∈ I)
    (l : ℝ) {s t : ℝ} (h : |s| ≤ |t|) : nu (vec l 1 t) I ≤ nu (vec l 1 s) I := by
  have hcl : ∀ z, nu (vec l 1 z) (closure I) = nu (vec l 1 z) I := by
    intro z
    obtain ⟨p, -, -, hp, -⟩ := exists_density (vec_ne_zero l z)
    refine (measure_congr ?_).symm
    have h0 : volume (frontier I) = 0 := hc.addHaar_frontier volume
    have h1 : nu (vec l 1 z) (frontier I) = 0 := by
      rw [hp]; exact withDensity_absolutelyContinuous _ _ h0
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 subset_closure]; simp
    · exact measure_mono_null (sdiff_subset_sdiff_right interior_subset) h1
  rw [← hcl t, ← hcl s, nu_vec isClosed_closure.measurableSet, nu_vec isClosed_closure.measurableSet]
  refine lintegral_mono fun y => slab_anti isClosed_closure hc.closure ?_ l ?_
  · intro x hx
    exact map_mem_closure continuous_neg hx hs
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem dens_eq {v : E3} {p : ℝ → ℝ} (hm : Measurable p)
    (hp : nu v = volume.withDensity (fun r => ENNReal.ofReal (p r))) (q : ℝ) :
    dens q v = ∫⁻ r, ENNReal.ofReal (p r) ^ q := by
  rw [dens, hp]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity volume hm.ennreal_ofReal] with r hr
  rw [hr]

theorem dens_ne_top {q : ℝ} (hq : 0 < q) {v : E3} (hv : v ≠ 0) : dens q v ≠ ∞ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [this, dens_pos_smul hu hq.le hn, dens_unit hu hq.le]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  obtain ⟨M, hM, h⟩ := dirMoment_bound hq (isCompact_box 1)
  exact ((h ⟨_, by simpa using hu⟩).trans_lt hM.lt_top).ne

theorem dens_pos {q : ℝ} (hq : 0 < q) {v : E3} (hv : v ≠ 0) : 0 < dens q v := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have : v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [this, dens_pos_smul hu hq.le hn, dens_unit hu hq.le]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' ?_
  obtain ⟨b, hb⟩ := exists_basis hu
  rw [← hb, dirMoment_frame]
  exact (moment_pos ((body_box (a := 1) fun i => by simp).preimage (frame b))).ne'

theorem dens_anti {q : ℝ} (hq : 1 < q) (l : ℝ) {s t : ℝ} (h : |s| ≤ |t|) :
    dens q (vec l 1 t) ≤ dens q (vec l 1 s) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨p, pm, p0, hp, pe, pc⟩ := exists_density (vec_ne_zero l t)
  obtain ⟨w, wm, w0, hw, -, -⟩ := exists_density (vec_ne_zero l s)
  have hA := dens_ne_top hq0 (vec_ne_zero l t)
  have hA0 := (dens_pos hq0 (vec_ne_zero l t)).ne'
  set A := dens q (vec l 1 t) with hAd
  set B := dens q (vec l 1 s) with hBd
  have eA : A = ∫⁻ r, ENNReal.ofReal (p r) ^ q := dens_eq pm hp q
  have eB : B = ∫⁻ r, ENNReal.ofReal (w r) ^ q := dens_eq wm hw q
  -- testing against `p ^ (q - 1)`
  set f : ℝ → ℝ := fun r => p r ^ (q - 1) with hf
  have fm : Measurable f := pm.pow_const _
  have f0 : ∀ r, 0 ≤ f r := fun r => Real.rpow_nonneg (p0 r) _
  have hcomp : ∫⁻ r, ENNReal.ofReal (f r) ∂nu (vec l 1 t) ≤ ∫⁻ r, ENNReal.ofReal (f r) ∂nu (vec l 1 s) := by
    rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall f0) fm.aemeasurable,
      lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall f0) fm.aemeasurable]
    refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
    have hz : 0 < z := hz
    have hset : {r | z < f r} = {r | z ^ (q - 1)⁻¹ < p r} := by
      ext r
      simp only [mem_ofPred_eq, hf]
      rw [← Real.rpow_lt_rpow_iff (by positivity) (Real.rpow_nonneg (p0 r) _)
        (inv_pos.2 (by linarith : 0 < q - 1)), ← Real.rpow_mul (p0 r),
        mul_inv_cancel₀ (by linarith), Real.rpow_one]
    rw [hset]
    exact nu_mono (pc _ (by positivity))
      (fun x hx => by simpa only [mem_ofPred_eq, pe] using hx) l h
  have i1 : ∫⁻ r, ENNReal.ofReal (f r) ∂nu (vec l 1 t) = A := by
    rw [hp, lintegral_withDensity_eq_lintegral_mul _ pm.ennreal_ofReal fm.ennreal_ofReal, eA]
    refine lintegral_congr fun r => ?_
    rw [Pi.mul_apply, hf, ENNReal.ofReal_rpow_of_nonneg (p0 r) hq0.le, ← ENNReal.ofReal_mul (p0 r)]
    congr 1
    change p r * p r ^ (q - 1) = _
    rw [← Real.rpow_one_add' (p0 r) (by rw [add_sub_cancel]; exact hq0.ne'), add_sub_cancel]
  have i2 : ∫⁻ r, ENNReal.ofReal (f r) ∂nu (vec l 1 s)
      = ∫⁻ r, ((fun r => ENNReal.ofReal (w r)) * fun r => ENNReal.ofReal (f r)) r := by
    rw [hw, lintegral_withDensity_eq_lintegral_mul _ wm.ennreal_ofReal fm.ennreal_ofReal]
  have hc : q.HolderConjugate (q / (q - 1)) := Real.HolderConjugate.conjExponent hq
  have hol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc wm.ennreal_ofReal.aemeasurable
    fm.ennreal_ofReal.aemeasurable
  have i3 : ∫⁻ r, ENNReal.ofReal (f r) ^ (q / (q - 1)) = A := by
    rw [eA]
    refine lintegral_congr fun r => ?_
    rw [hf, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (p0 r) _)
      (div_nonneg hq0.le (by linarith)), ENNReal.ofReal_rpow_of_nonneg (p0 r) hq0.le,
      ← Real.rpow_mul (p0 r), mul_div_cancel₀ _ (by linarith : q - 1 ≠ 0)]
  rw [← i2, i3, ← eB] at hol
  have hfin := (i1.symm.le.trans hcomp).trans hol
  -- divide by `A ^ (1 - 1/q)`
  have e : 1 / (q / (q - 1)) = 1 - 1 / q := by
    have : q - 1 ≠ 0 := by linarith
    field_simp
  rw [e] at hfin
  have hAp : A ^ (1 - 1 / q) ≠ 0 := by
    intro h0
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with h0 | h0
    · exact hA0 h0.1
    · exact hA h0.1
  have hAt : A ^ (1 - 1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hA0 hA
  have hsplit : A = A ^ (1 / q) * A ^ (1 - 1 / q) := by
    rw [← ENNReal.rpow_add _ _ hA0 hA]; simp
  have h3 : A ^ (1 / q) ≤ B ^ (1 / q) := by
    have h4 : A ^ (1 / q) * A ^ (1 - 1 / q) ≤ B ^ (1 / q) * A ^ (1 - 1 / q) := hsplit ▸ hfin
    exact (ENNReal.mul_le_mul_iff_left hAp hAt).1 h4
  exact (ENNReal.rpow_le_rpow_iff (by positivity)).1 h3

end PlaneSections
end

module

public import Mathlib
public import PlaneSections.Main
public import PlaneSections.Unimodal
public import PlaneSections.Weight

@[expose] public section

/-!
# Failure of concavity for every exponent `q ≥ 8`
-/

open MeasureTheory Set Module Topology Metric Filter
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- The quadratic form with coefficients `(b i) ^ 2`. -/
def qf (b : Fin 3 → ℝ) (v : E3) : ℝ := (b 0 * v 0) ^ 2 + (b 1 * v 1) ^ 2 + (b 2 * v 2) ^ 2

theorem qf_nonneg (b : Fin 3 → ℝ) (v : E3) : 0 ≤ qf b v := by unfold qf; positivity

theorem continuous_qf (b : Fin 3 → ℝ) : Continuous (qf b) := by
  have : ∀ i : Fin 3, Continuous fun v : E3 => v i :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  unfold qf
  have h0 := this 0; have h1 := this 1; have h2 := this 2
  fun_prop

theorem qf_smul (b : Fin 3 → ℝ) (r : ℝ) (v : E3) : qf b (r • v) = r ^ 2 * qf b v := by
  simp only [qf, PiLp.smul_apply, smul_eq_mul]; ring

theorem qf_norm (b : Fin 3 → ℝ) (v : E3) : qf b v = ‖dg b v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; rfl

theorem qf_pos {b : Fin 3 → ℝ} (hb : ∀ i, b i ≠ 0) {v : E3} (hv : v ≠ 0) : 0 < qf b v := by
  rw [qf_norm]
  refine pow_pos (norm_pos_iff.2 fun h => hv ?_) 2
  ext i
  have := congrArg (fun w : E3 => w i) h
  simpa [hb i] using this

/-- The integrand on the sphere for the box with inverse half side lengths `b`. -/
noncomputable def boxF (q : ℝ) (b : Fin 3 → ℝ) (v : E3) : ℝ≥0∞ :=
  dens q v * ENNReal.ofReal (qf b v ^ ((q - 4) / 2))

theorem measurable_boxF {q : ℝ} (hq : 0 ≤ q) (b : Fin 3 → ℝ) : Measurable (boxF q b) :=
  (measurable_dens hq).mul ((continuous_qf b).measurable.pow_const _).ennreal_ofReal

theorem hom3_boxF {q : ℝ} (hq : 0 ≤ q) (b : Fin 3 → ℝ) : Hom3 (boxF q b) := by
  intro v hv r hr
  have h : 0 < |r| := abs_pos.2 hr
  rw [boxF, boxF, dens_smul hq hv hr, qf_smul, Real.mul_rpow (sq_nonneg _) (qf_nonneg _ _),
    ENNReal.ofReal_mul (by positivity)]
  have e : (|r| ^ 3)⁻¹ = |r| ^ (1 - q) * (r ^ 2) ^ ((q - 4) / 2) := by
    rw [← sq_abs, ← Real.rpow_natCast |r| 2, ← Real.rpow_mul h.le, ← Real.rpow_add h,
      ← Real.rpow_natCast |r| 3, ← Real.rpow_neg h.le]
    congr 1; push_cast; ring
  rw [e, ENNReal.ofReal_mul (by positivity)]
  ring

theorem hom3_comp {F : E3 → ℝ≥0∞} (hF : Hom3 F) {T : E3 →ₗ[ℝ] E3} (hT : ∀ v, v ≠ 0 → T v ≠ 0) :
    Hom3 fun v => F (T v) := by
  intro v hv r hr
  simp only [map_smul]
  exact hF _ (hT v hv) r hr

theorem ne_zero_of_sphere (n : S2) : (n : E3) ≠ 0 := by
  intro h; have := n.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this

/-- Linear change of variables in integrals over the sphere. -/
theorem sphere_linear {F : E3 → ℝ≥0∞} (hF : Measurable F) (hh : Hom3 F) {T : E3 →ₗ[ℝ] E3}
    (hd : LinearMap.det T ≠ 0) :
    ∫⁻ n : S2, F (T n) ∂(volume : Measure E3).toSphere = ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere := by
  have inj : ∀ v, v ≠ 0 → T v ≠ 0 := by
    intro v hv h
    exact hv ((LinearMap.equivOfDetNeZero T hd).injective (by simpa using h))
  have Tc : Continuous T := T.continuous_of_finiteDimensional
  let U := (LinearMap.equivOfDetNeZero T hd).symm
  have hU : ∀ v, U (T v) = v := fun v => (LinearMap.equivOfDetNeZero T hd).symm_apply_apply v
  have Uc : Continuous U := U.toLinearMap.continuous_of_finiteDimensional
  have U0 : ∀ v, v ≠ 0 → U v ≠ 0 := fun v hv h => hv (by simpa using h)
  have g1 := lintegral_gauge (hF.comp Tc.measurable) (hom3_comp hh inj) (g := fun v => ‖v‖)
    measurable_norm (fun v r hr => by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr])
    (ae_of_all _ fun n => norm_pos_iff.2 (ne_zero_of_sphere n))
  have g2 := lintegral_gauge hF hh (g := fun v => ‖U v‖)
    Uc.norm.measurable (fun v r hr => by rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr])
    (ae_of_all _ fun n => norm_pos_iff.2 (U0 _ (ne_zero_of_sphere n)))
  have hm : Measurable fun v => F v * (ENNReal.ofReal ‖U v‖ * ell ‖U v‖) :=
    hF.mul (Uc.norm.measurable.ennreal_ofReal.mul (measurable_ell.comp Uc.norm.measurable))
  have cv := lintegral_map (μ := (volume : Measure E3)) hm Tc.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd, lintegral_smul_measure, g2] at cv
  simp only [hU] at cv
  have g1' : ∫⁻ v, F (T v) * (ENNReal.ofReal ‖v‖ * ell ‖v‖) = ellInt * ∫⁻ n : S2, F (T n) ∂(volume : Measure E3).toSphere := g1
  rw [g1', smul_eq_mul] at cv
  have : ellInt * ∫⁻ n : S2, F (T n) ∂(volume : Measure E3).toSphere
      = ellInt * (ENNReal.ofReal |(LinearMap.det T)⁻¹| * ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere) := by
    rw [← cv]; ring
  exact (ENNReal.mul_right_inj ellInt_ne_zero ellInt_ne_top).1 this

theorem avgE_box {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) {q : ℝ} (hq : 0 ≤ q) :
    avgE (volume : Measure E3).toSphere q (box a) = ENNReal.ofReal ((a 0 * a 1 * a 2) ^ (q - 1))
      * ∫⁻ n : S2, boxF q (fun i => (a i)⁻¹) n ∂(volume : Measure E3).toSphere := by
  have hV : 0 < a 0 * a 1 * a 2 := mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)
  have h1 := sphere_linear (measurable_boxF hq fun i => (a i)⁻¹) (hom3_boxF hq fun i => (a i)⁻¹)
    (T := dg a) (by rw [det_dg]; exact hV.ne')
  have h2 : ∀ n : S2, dirMoment q (box a) n
      = ENNReal.ofReal ((a 0 * a 1 * a 2) ^ q) * boxF q (fun i => (a i)⁻¹) (dg a n) := by
    intro n
    have hn : ‖(n : E3)‖ = 1 := by simp
    rw [dirMoment_box ha hn hq, ENNReal.ofReal_rpow_of_nonneg hV.le hq, boxF, qf_norm]
    have : dg (fun i => (a i)⁻¹) (dg a n) = n := by
      ext i; simp [inv_mul_cancel_left₀ (ha i).ne']
    rw [this, hn]; simp
  rw [avgE]
  simp only [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, det_dg, abs_of_pos (inv_pos.2 hV),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hV, Real.rpow_one,
    div_eq_mul_inv]

/-- Exchange of the last two coordinates. -/
noncomputable def sw : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

@[simp] theorem sw_zero (v : E3) : sw v 0 = v 0 := rfl
@[simp] theorem sw_one (v : E3) : sw v 1 = v 2 := rfl
@[simp] theorem sw_two (v : E3) : sw v 2 = v 1 := rfl

theorem dens_sw (q : ℝ) (v : E3) : dens q (sw v) = dens q v := by
  rw [dens, dens, nu_isometry sw]
  intro x
  simp only [cube, box, mem_ofPred_eq, Fin.forall_fin_succ, Pi.one_apply]
  change (|sw x 0| ≤ 1 ∧ |sw x 1| ≤ 1 ∧ |sw x 2| ≤ 1 ∧ _) ↔ (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ _)
  rw [sw_zero, sw_one, sw_two]
  simp only [IsEmpty.forall_iff, and_true]
  tauto

theorem sphere_sw {F : E3 → ℝ≥0∞} (hF : Measurable F) (hh : Hom3 F) :
    ∫⁻ n : S2, F (sw n) ∂(volume : Measure E3).toSphere = ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere := by
  have hd : |LinearMap.det sw.toLinearEquiv.toLinearMap| = 1 := by
    have h : sw.toLinearEquiv.toLinearMap ∘ₗ sw.toLinearEquiv.toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      ext i; fin_cases i <;> rfl
    have h := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    have h2 := congrArg abs h
    rw [abs_mul, abs_one] at h2
    nlinarith [abs_nonneg (LinearMap.det sw.toLinearEquiv.toLinearMap)]
  have h0 : LinearMap.det sw.toLinearEquiv.toLinearMap ≠ 0 := by
    intro h; rw [h, abs_zero] at hd; exact zero_ne_one hd
  have := sphere_linear hF hh (T := sw.toLinearEquiv.toLinearMap) h0
  rw [abs_inv, hd, inv_one, ENNReal.ofReal_one, one_mul] at this
  exact this

/-- The half-space weight. -/
noncomputable def om (v : E3) : ℝ≥0∞ :=
  if |v 2| < |v 1| then 1 else if |v 1| < |v 2| then 0 else 2⁻¹

theorem om_add (v : E3) : om v + om (sw v) = 1 := by
  simp only [om, sw_one, sw_two]
  rcases lt_trichotomy |v 1| |v 2| with h | h | h
  · simp [h, h.not_gt]
  · simp [h, ENNReal.inv_two_add_inv_two]
  · simp [h, h.not_gt]

theorem measurable_om : Measurable om := by
  have : ∀ i : Fin 3, Measurable fun v : E3 => |v i| :=
    fun i => (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.abs.measurable
  exact Measurable.ite (measurableSet_lt (this 2) (this 1)) measurable_const
    (Measurable.ite (measurableSet_lt (this 1) (this 2)) measurable_const measurable_const)

theorem om_smul {r : ℝ} (hr : r ≠ 0) (v : E3) : om (r • v) = om v := by
  have h : 0 < |r| := abs_pos.2 hr
  simp only [om, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_lt_mul_iff_right₀ h]

theorem hom3_om {F : E3 → ℝ≥0∞} (hF : Hom3 F) : Hom3 fun v => om v * F v := by
  intro v hv r hr
  simp only [om_smul hr, hF v hv r hr]; ring

theorem hom3_add {F G : E3 → ℝ≥0∞} (hF : Hom3 F) (hG : Hom3 G) : Hom3 fun v => F v + G v := by
  intro v hv r hr
  simp only [hF v hv r hr, hG v hv r hr]; ring

theorem sphere_sym {F : E3 → ℝ≥0∞} (hF : Measurable F) (hh : Hom3 F) :
    ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere = ∫⁻ n : S2, om n * (F n + F (sw n)) ∂(volume : Measure E3).toSphere := by
  have sm : Measurable sw := sw.continuous.measurable
  have h1 := sphere_sw (measurable_om.mul (hF.comp sm)) (hom3_om (hom3_comp hh
    (T := sw.toLinearEquiv.toLinearMap) fun v hv h => hv (sw.map_eq_zero_iff.1 h)))
  have h2 : ∀ v : E3, sw (sw v) = v := by
    intro v; ext i; fin_cases i <;> rfl
  have cs : Measurable fun n : S2 => (n : E3) := measurable_subtypeVal
  calc ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere = ∫⁻ n : S2, (om n * F n + om (sw n) * F n) ∂(volume : Measure E3).toSphere :=
        lintegral_congr fun n => by rw [← add_mul, om_add, one_mul]
    _ = ∫⁻ n : S2, om n * F n ∂(volume : Measure E3).toSphere + ∫⁻ n : S2, om (sw n) * F n ∂(volume : Measure E3).toSphere :=
        lintegral_add_left ((measurable_om.mul hF).comp cs) _
    _ = ∫⁻ n : S2, om n * F n ∂(volume : Measure E3).toSphere + ∫⁻ n : S2, om n * F (sw n) ∂(volume : Measure E3).toSphere := by
        congr 1
        refine Eq.trans (lintegral_congr fun n => ?_) h1
        change _ = om (sw n) * F (sw (sw n))
        rw [h2]
    _ = _ := by
        rw [← lintegral_add_left (f := fun n : S2 => om n * F n) ((measurable_om.mul hF).comp cs)]
        exact lintegral_congr fun n => (mul_add _ _ _).symm

/-- The integrand in the chart. -/
noncomputable def chartF (q : ℝ) (b : Fin 3 → ℝ) (w : ℝ × ℝ) : ℝ≥0∞ :=
  om (vec w.1 1 w.2) * (dens q (vec w.1 1 w.2) *
    ENNReal.ofReal (qf b (vec w.1 1 w.2) ^ ((q - 4) / 2) + qf b (vec w.1 w.2 1) ^ ((q - 4) / 2)))

theorem measurable_vec1 : Measurable fun w : ℝ × ℝ => vec w.1 1 w.2 :=
  (continuous_vec continuous_fst continuous_const continuous_snd).measurable

theorem measurable_vec2 : Measurable fun w : ℝ × ℝ => vec w.1 w.2 1 :=
  (continuous_vec continuous_fst continuous_snd continuous_const).measurable

theorem measurable_chartF {q : ℝ} (hq : 0 ≤ q) (b : Fin 3 → ℝ) : Measurable (chartF q b) :=
  (measurable_om.comp measurable_vec1).mul (((measurable_dens hq).comp measurable_vec1).mul
    ((((continuous_qf b).measurable.comp measurable_vec1).pow_const _).add
      (((continuous_qf b).measurable.comp measurable_vec2).pow_const _)).ennreal_ofReal)

theorem exists_boxChart {q : ℝ} (hq : 0 ≤ q) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ b : Fin 3 → ℝ,
    ∫⁻ n : S2, boxF q b n ∂(volume : Measure E3).toSphere = C * ∫⁻ w, chartF q b w := by
  obtain ⟨C, h0, h1, h⟩ := exists_chart
  refine ⟨C, h0, h1, fun b => ?_⟩
  have m := measurable_boxF hq b
  have hh := hom3_boxF hq b
  have sm : Measurable sw := sw.continuous.measurable
  rw [sphere_sym m hh, h (fun v => om v * (boxF q b v + boxF q b (sw v)))
    (measurable_om.mul (m.add (m.comp sm))) (hom3_om (hom3_add hh (hom3_comp hh
    (T := sw.toLinearEquiv.toLinearMap) fun v hv h => hv (sw.map_eq_zero_iff.1 h))))]
  congr 1
  refine lintegral_congr fun w => ?_
  have e : sw (vec w.1 1 w.2) = vec w.1 w.2 1 := by ext i; fin_cases i <;> rfl
  rw [chartF, ENNReal.ofReal_add (Real.rpow_nonneg (qf_nonneg _ _) _)
    (Real.rpow_nonneg (qf_nonneg _ _) _), boxF, boxF, dens_sw, e, ← mul_add]

/-- The weight after integration over the first coordinate. -/
noncomputable def Gw (q t : ℝ) : ℝ≥0∞ := ∫⁻ l, dens q (vec l 1 t)

theorem measurable_Gw {q : ℝ} (hq : 0 ≤ q) : Measurable (Gw q) :=
  Measurable.lintegral_prod_left' (f := fun w : ℝ × ℝ => dens q (vec w.1 1 w.2))
    ((measurable_dens hq).comp measurable_vec1)

theorem Gw_pos {q : ℝ} (hq : 0 < q) (t : ℝ) : 0 < Gw q t := by
  have hm : Measurable fun l : ℝ => dens q (vec l 1 t) := (measurable_dens hq.le).comp
    (continuous_vec continuous_id continuous_const continuous_const).measurable
  rw [Gw, lintegral_pos_iff_support hm]
  have : Function.support (fun l : ℝ => dens q (vec l 1 t)) = univ :=
    eq_univ_of_forall fun l => (dens_pos hq (vec_ne_zero l t)).ne'
  rw [this]; simp

theorem lintegral_slab {q : ℝ} (hq : 0 ≤ q) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : ℝ × ℝ, om (vec w.1 1 w.2) * (dens q (vec w.1 1 w.2) * f w.2)
      = ∫⁻ t in Icc (-1:ℝ) 1, Gw q t * f t := by
  have hm : Measurable fun w : ℝ × ℝ => om (vec w.1 1 w.2) * (dens q (vec w.1 1 w.2) * f w.2) :=
    (measurable_om.comp measurable_vec1).mul (((measurable_dens hq).comp measurable_vec1).mul
      (hf.comp measurable_snd))
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hm, ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr_ae ?_
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]
  have h2 : ∀ᵐ t : ℝ, t ≠ -1 := by simp [ae_iff]
  filter_upwards [h1, h2] with t ht1 ht2
  have hmd : Measurable fun l : ℝ => dens q (vec l 1 t) := (measurable_dens hq).comp
    (continuous_vec continuous_id continuous_const continuous_const).measurable
  by_cases ht : t ∈ Icc (-1:ℝ) 1
  · have : |t| < 1 := abs_lt.2 ⟨lt_of_le_of_ne ht.1 (Ne.symm ht2), lt_of_le_of_ne ht.2 ht1⟩
    have ho : ∀ l, om (vec l 1 t) = 1 := fun l => by simp [om, this]
    simp only [indicator_of_mem ht, ho, one_mul]
    rw [lintegral_mul_const _ hmd]; rfl
  · have : 1 < |t| := not_le.1 fun h => ht (abs_le.1 h)
    have ho : ∀ l, om (vec l 1 t) = 0 := fun l => by simp [om, this, this.not_gt]
    simp [indicator_of_notMem ht, ho]

/-- The inverse half side lengths of the boxes. -/
noncomputable def bb (R s : ℝ) : Fin 3 → ℝ := ![R⁻¹, (1 + s)⁻¹, (1 - s)⁻¹]

theorem qf_bb (R s x y z : ℝ) :
    qf (bb R s) (vec x y z) = (R⁻¹ * x) ^ 2 + ((1 + s)⁻¹ * y) ^ 2 + ((1 - s)⁻¹ * z) ^ 2 := rfl

/-- The thin limit: for large `R` the centre box has the smaller moment. -/
theorem chart_lt {q : ℝ} (hq : 8 ≤ q) {s : ℝ} (hs : s ^ 2 = 1 / 100) :
    ∀ᶠ R : ℝ in atTop, ∫⁻ w, chartF q (bb R 0) w
      < ENNReal.ofReal ((99/100) ^ (q - 1)) * ∫⁻ w, chartF q (bb R s) w := by
  have hq0 : 0 ≤ q := by linarith
  set a := (q - 4) / 2 with ha
  have ha2 : 2 ≤ a := by rw [ha]; linarith
  have ha0 : 0 ≤ a := by linarith
  obtain ⟨e, he0, he1, he⟩ := weight_ineq ha2
  have habs : |s| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, hs]; norm_num
  obtain ⟨hs1, hs2⟩ := abs_lt.1 habs
  -- the limit of the centre boxes
  set B : ℝ → ℝ := fun t => 2 * (1 + t ^ 2) ^ a with hB
  set A : ℝ → ℝ := fun t => (99/100) ^ 3 * (((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ a
            + (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ a) with hA
  have mA : Measurable A := by fun_prop
  have mB : Measurable B := by fun_prop
  have B1 : ∀ t, 1 ≤ B t := by
    intro t
    have : 1 ≤ (1 + t ^ 2) ^ a := Real.one_le_rpow (by nlinarith [sq_nonneg t]) ha0
    simp only [hB]; linarith
  have fin1 : ∫⁻ w, chartF q (bb 1 0) w ≠ ∞ := by
    obtain ⟨C, C0, C1, hC⟩ := exists_boxChart hq0
    have h1 := avgE_box (a := 1) (fun i => by simp) hq0
    have h2 : avgE (volume : Measure E3).toSphere q (box 1) ≠ ∞ := avgE_ne_top (by linarith) (isCompact_box 1)
    have hb : (fun i => ((1 : Fin 3 → ℝ) i)⁻¹) = bb 1 0 := by
      ext i; fin_cases i <;> simp [bb]
    rw [h1, hb, hC] at h2
    simp only [Pi.one_apply, mul_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at h2
    intro h
    rw [h, ENNReal.mul_top C0] at h2
    exact h2 rfl
  set L : ℝ × ℝ → ℝ≥0∞ := fun w =>
    om (vec w.1 1 w.2) * (dens q (vec w.1 1 w.2) * ENNReal.ofReal (B w.2)) with hL
  have dom : ∀ R : ℝ, 1 ≤ R → ∀ w, chartF q (bb R 0) w ≤ chartF q (bb 1 0) w := by
    intro R hR w
    rw [chartF, chartF]
    refine mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _) _
    have : (R⁻¹ * w.1) ^ 2 ≤ ((1:ℝ)⁻¹ * w.1) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ one_pos hR) 2
    refine add_le_add (Real.rpow_le_rpow (qf_nonneg _ _) ?_ ha0)
      (Real.rpow_le_rpow (qf_nonneg _ _) ?_ ha0) <;>
    · rw [qf_bb, qf_bb]; linarith
  have lim : Tendsto (fun R : ℝ => ∫⁻ w, chartF q (bb R 0) w) atTop (𝓝 (∫⁻ w, L w)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (chartF q (bb 1 0))
      (Eventually.of_forall fun R => measurable_chartF hq0 _) ?_ fin1 (ae_of_all _ fun w => ?_)
    · filter_upwards [eventually_ge_atTop 1] with R hR
      exact ae_of_all _ (dom R hR)
    · simp only [chartF, hL]
      have t1 : ∀ x y : ℝ, Tendsto (fun R : ℝ => qf (bb R 0) (vec w.1 x y) ^ a) atTop
          (𝓝 ((x ^ 2 + y ^ 2) ^ a)) := by
        intro x y
        have hc : Continuous fun z : ℝ => ((z * w.1) ^ 2 + x ^ 2 + y ^ 2) ^ a := by
          refine Continuous.rpow_const (by fun_prop) fun _ => Or.inr ha0
        have := (hc.tendsto 0).comp tendsto_inv_atTop_zero
        simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at this
        refine this.congr fun R => ?_
        simp only [Function.comp, qf_bb, add_zero, sub_zero, inv_one, one_mul]
      have t2 := (t1 1 w.2).add (t1 w.2 1)
      have e2 : ((1:ℝ) ^ 2 + w.2 ^ 2) ^ a + (w.2 ^ 2 + 1 ^ 2) ^ a = B w.2 := by
        simp only [hB, one_pow, add_comm (w.2 ^ 2) 1]; ring
      rw [e2] at t2
      have t3 := (ENNReal.continuous_ofReal.tendsto _).comp t2
      have hd := dens_ne_top (q := q) (by linarith) (vec_ne_zero w.1 w.2)
      have ho : om (vec w.1 1 w.2) ≠ ∞ := by
        unfold om; split_ifs <;> simp
      exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul t3 (Or.inr hd)) (Or.inr ho)
  -- the limit is finite and smaller than the bound for the other box
  have limval : ∫⁻ w, L w = ∫⁻ t in Icc (-1:ℝ) 1, Gw q t * ENNReal.ofReal (B t) :=
    lintegral_slab hq0 mB.ennreal_ofReal
  have finL : ∫⁻ w, L w ≠ ∞ := by
    refine ne_top_of_le_ne_top fin1 (le_of_tendsto lim ?_)
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact lintegral_mono (dom R hR)
  have strict := weighted_lt (measurable_Gw hq0)
    (fun s t h => lintegral_mono fun l => dens_anti (by linarith) l h) (Gw_pos (by linarith)) mA mB B1
    (fun t => by simp only [hA]; positivity) (limval ▸ finL) (k := 2 * (99/100) ^ 3) (b := a / 50) (e := e)
    (by norm_num) (by linarith) he0 he1 (he s hs)
  rw [← limval] at strict
  -- the lower bound for the other box
  have low : ∀ R : ℝ, ∫⁻ t in Icc (-1:ℝ) 1, Gw q t * ENNReal.ofReal (A t)
      ≤ ENNReal.ofReal ((99/100) ^ (q - 1)) * ∫⁻ w, chartF q (bb R s) w := by
    intro R
    rw [← lintegral_slab hq0 mA.ennreal_ofReal, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    rw [chartF]
    calc _ ≤ om (vec w.1 1 w.2) * (dens q (vec w.1 1 w.2) * (ENNReal.ofReal ((99/100) ^ (q - 1)) *
          ENNReal.ofReal (qf (bb R s) (vec w.1 1 w.2) ^ a + qf (bb R s) (vec w.1 w.2 1) ^ a))) := by
          refine mul_le_mul_right (mul_le_mul_right ?_ _) _
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have p1 : (1 + s) ≠ 0 := by linarith
          have p2 : (1 - s) ≠ 0 := by linarith
          have u1 : (1 + s) * (1 - s) = 99 / 100 := by
            have : (1 + s) * (1 - s) = 1 - s ^ 2 := by ring
            rw [this, hs]; norm_num
          have i1 : (1 + s)⁻¹ = (99/100)⁻¹ * (1 - s) := by
            rw [← u1]; field_simp
          have i2 : (1 - s)⁻¹ = (99/100)⁻¹ * (1 + s) := by
            rw [← u1]; field_simp
          have step : ∀ x y : ℝ, (99/100:ℝ) ^ 3 * (x ^ 2 * (1 - s) ^ 2 + y ^ 2 * (1 + s) ^ 2) ^ a
              ≤ (99/100) ^ (q - 1) * qf (bb R s) (vec w.1 x y) ^ a := by
            intro x y
            have hY : 0 ≤ x ^ 2 * (1 - s) ^ 2 + y ^ 2 * (1 + s) ^ 2 := by positivity
            have h1 : (99/100:ℝ)⁻¹ ^ 2 * (x ^ 2 * (1 - s) ^ 2 + y ^ 2 * (1 + s) ^ 2)
                ≤ qf (bb R s) (vec w.1 x y) := by
              rw [qf_bb, i1, i2]
              nlinarith [sq_nonneg (R⁻¹ * w.1)]
            have h2 := Real.rpow_le_rpow (by positivity) h1 ha0
            rw [Real.mul_rpow (by positivity) hY] at h2
            have h3 := mul_le_mul_of_nonneg_left h2
              (by positivity : (0:ℝ) ≤ (99/100) ^ (q - 1))
            refine le_trans (le_of_eq ?_) h3
            rw [← mul_assoc]
            congr 1
            rw [← Real.rpow_natCast (99/100:ℝ)⁻¹ 2, ← Real.rpow_mul (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
            congr 1; rw [ha]; push_cast; ring
          have g1 := step 1 w.2
          have g2 := step w.2 1
          simp only [one_pow, one_mul] at g1 g2
          simp only [hA]
          linarith
      _ = _ := by ring
  filter_upwards [lim.eventually_lt_const strict] with R hR
  exact hR.trans_le (low R)

theorem avgE_lt {q : ℝ} (hq : 8 ≤ q) {s : ℝ} (hs : s ^ 2 = 1 / 100) :
    ∀ᶠ R : ℝ in atTop, avgE (volume : Measure E3).toSphere q (box ![R, 1, 1]) < avgE (volume : Measure E3).toSphere q (box ![R, 1 + s, 1 - s]) := by
  have hq0 : 0 ≤ q := by linarith
  obtain ⟨C, C0, C1, hC⟩ := exists_boxChart hq0
  have habs : |s| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, hs]; norm_num
  obtain ⟨hs1, hs2⟩ := abs_lt.1 habs
  filter_upwards [chart_lt hq hs, eventually_gt_atTop 0] with R hR h0
  have b1 : (fun i => ((![R, 1, 1] : Fin 3 → ℝ) i)⁻¹) = bb R 0 := by
    ext i; fin_cases i <;> simp [bb]
  have b2 : (fun i => ((![R, 1 + s, 1 - s] : Fin 3 → ℝ) i)⁻¹) = bb R s := by
    ext i; fin_cases i <;> simp [bb]
  rw [avgE_box (fun i => by fin_cases i <;> simp [h0]) hq0,
    avgE_box (fun i => by fin_cases i <;> simp <;> linarith) hq0, b1, b2, hC, hC]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  have u1 : R * (1 + s) * (1 - s) = R * (99 / 100) := by
    have : R * (1 + s) * (1 - s) = R * (1 - s ^ 2) := by ring
    rw [this, hs]; norm_num
  rw [u1, Real.mul_rpow h0.le (by norm_num), ENNReal.ofReal_mul (by positivity)]
  have hRp : 0 < R ^ (q - 1) := by positivity
  have := ENNReal.mul_lt_mul_right (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hRp).ne' C0).ne'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top C1) hR
  calc _ = _ := by ring
    _ < _ := this
    _ = _ := by ring

theorem avgE_mono {q : ℝ} (hq : 0 ≤ q) {K L : Set E3} (hL : IsCompact L) (h : K ⊆ L) :
    avgE (volume : Measure E3).toSphere q K ≤ avgE (volume : Measure E3).toSphere q L := by
  refine lintegral_mono fun n => ?_
  obtain ⟨b, hb⟩ := exists_frame n
  rw [← hb, dirMoment_frame, dirMoment_frame]
  exact moment_mono hq ((frame b).toHomeomorph.isCompact_preimage.2 hL) (preimage_mono h)

theorem sectionMoment_lt {q : ℝ} (hq : 0 < q) {K L : Set E3} (hK : IsCompact K) (hL : IsCompact L)
    (h : avgE (volume : Measure E3).toSphere q K < avgE (volume : Measure E3).toSphere q L) : sectionMoment q K < sectionMoment q L := by
  have hc : 0 < ((volume : Measure E3).toSphere.real univ)⁻¹ :=
    inv_pos.2 (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero (volume : Measure E3)))
      (measure_ne_top _ _))
  have e : ∀ K, sectionMoment q K = ((volume : Measure E3).toSphere.real univ)⁻¹ * avgMoment (volume : Measure E3).toSphere q K := by
    intro K; rw [sectionMoment, average_eq, smul_eq_mul]; rfl
  rw [e, e, avgMoment_eq hq hK, avgMoment_eq hq hL]
  exact mul_lt_mul_of_pos_left ((ENNReal.toReal_lt_toReal h.ne_top (avgE_ne_top hq hL)).2 h) hc

theorem sectionMoment_nonneg (q : ℝ) (K : Set E3) : 0 ≤ sectionMoment q K := by
  rw [sectionMoment, average_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg fun n => integral_nonneg fun r => Real.rpow_nonneg (sectionArea_nonneg _ _ _) _)

/-- **Failure for large exponents.** For every `q ≥ 8` the concavity inequality fails at the
midpoint for two boxes with half side lengths `(R, 11/10, 9/10)` and `(R, 9/10, 11/10)`. -/
theorem sectionMoment_not_concave {q : ℝ} (hq : 8 ≤ q) : ∃ R : ℝ, 0 < R ∧
    sectionMoment q (mix (1/2) (box ![R, 11/10, 9/10]) (box ![R, 9/10, 11/10])) ^ (1 + 2 * q)⁻¹
      < (1 - 1/2) * sectionMoment q (box ![R, 11/10, 9/10]) ^ (1 + 2 * q)⁻¹
        + 1/2 * sectionMoment q (box ![R, 9/10, 11/10]) ^ (1 + 2 * q)⁻¹ := by
  have hq0 : 0 < q := by linarith
  obtain ⟨R, h0, h1, h2⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((avgE_lt hq (s := 1/10) (by norm_num)).and (avgE_lt hq (s := -(1/10)) (by norm_num)))).exists
  have e1 : (1:ℝ) + 1/10 = 11/10 := by norm_num
  have e2 : (1:ℝ) - 1/10 = 9/10 := by norm_num
  have e3 : (1:ℝ) + -(1/10) = 9/10 := by norm_num
  have e4 : (1:ℝ) - -(1/10) = 11/10 := by norm_num
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  refine ⟨R, h0, ?_⟩
  set K := box ![R, 11/10, 9/10]
  set L := box ![R, 9/10, 11/10]
  have hsub : mix (1/2) K L ⊆ box ![R, 1, 1] := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_mix_iff.1 hx
    intro i
    have h1 := hy i
    have h2 := hz i
    have h3 : |((1 - 1/2 : ℝ) • y + (1/2 : ℝ) • z) i| ≤ 1/2 * |y i| + 1/2 * |z i| := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul]; norm_num
    refine h3.trans ?_
    fin_cases i <;> simp at h1 h2 ⊢ <;> linarith
  have hc := isCompact_box ![R, 1, 1]
  have hm := avgE_mono hq0.le hc hsub
  have hmix : IsCompact (mix (1/2) K L) := by
    have : IsClosed (mix (1/2) K L) := ((isCompact_box _).smul _ |>.add ((isCompact_box _).smul _)).isClosed
    exact hc.of_isClosed_subset this hsub
  have l1 := sectionMoment_lt hq0 hmix (isCompact_box _) (hm.trans_lt h1)
  have l2 := sectionMoment_lt hq0 hmix (isCompact_box _) (hm.trans_lt h2)
  have hp : 0 < (1 + 2 * q)⁻¹ := by positivity
  have r1 := Real.rpow_lt_rpow (sectionMoment_nonneg _ _) l1 hp
  have r2 := Real.rpow_lt_rpow (sectionMoment_nonneg _ _) l2 hp
  linarith

end PlaneSections
end

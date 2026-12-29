module

public import Mathlib
public import PlaneSections.Group

@[expose] public section

/-!
# Homogeneous functions of degree `-3`: from the sphere to an affine chart
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- The vector with the given coordinates. -/
noncomputable def vec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] theorem vec_zero (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec_one (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec_two (x y z : ℝ) : vec x y z 2 = z := rfl

theorem continuous_vec {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun p => vec (f p) (g p) (h p) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- One dimensional scaling. -/
theorem lintegral_scale {h : ℝ → ℝ≥0∞} (hh : Measurable h) {c : ℝ} (hc : 0 < c) :
    ∫⁻ r, h (c * r) = ENNReal.ofReal c⁻¹ * ∫⁻ r, h r := by
  have := lintegral_map (μ := (volume : Measure ℝ)) hh (measurable_const_mul c)
  rw [Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc)] at this
  rw [← this]; rfl

/-- Two dimensional scaling. -/
theorem lintegral_scale2 {h : ℝ × ℝ → ℝ≥0∞} (hh : Measurable h) {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ w, h w = ENNReal.ofReal (c ^ 2) * ∫⁻ w, h (c • w) := by
  have := lintegral_map (μ := (volume : Measure (ℝ × ℝ))) hh (measurable_const_smul c)
  rw [Measure.map_addHaar_smul _ hc, lintegral_smul_measure] at this
  rw [← this, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have e : c ^ 2 * |(c ^ finrank ℝ (ℝ × ℝ))⁻¹| = 1 := by
    have : finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [this, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity)]
  rw [e]; simp

/-- Polar coordinates in `ℝ³`. -/
theorem lintegral_polar {Φ : E3 → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ v, Φ v = ∫⁻ n : S2, (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) * Φ (r • (n : E3)))
      ∂(volume : Measure E3).toSphere := by
  have h0 : ∫⁻ v, Φ v = ∫⁻ v : ({0}ᶜ : Set E3), Φ v ∂((volume : Measure E3).comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have mp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hs : Measurable fun p : S2 × Ioi (0:ℝ) => Φ ((p.2 : ℝ) • (p.1 : E3)) :=
    hΦ.comp ((continuous_subtypeVal.comp continuous_snd).smul
      (continuous_subtypeVal.comp continuous_fst)).measurable
  have h1 := mp.lintegral_comp hs
  have h2 : ∀ v : ({0}ᶜ : Set E3), ((homeomorphUnitSphereProd E3 v).2 : ℝ) •
      ((homeomorphUnitSphereProd E3 v).1 : E3) = v := by
    intro v
    have hv : ‖(v : E3)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
    simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hv, one_smul]
  simp only [h2] at h1
  rw [h0, h1, lintegral_prod _ hs.aemeasurable]
  refine lintegral_congr fun n => ?_
  have hd : finrank ℝ E3 - 1 = 2 := by simp
  have hn : Measurable fun r : ℝ => Φ (r • (n : E3)) :=
    hΦ.comp (continuous_id.smul continuous_const).measurable
  have hn2 : Measurable fun y : Ioi (0:ℝ) => Φ ((y:ℝ) • (n : E3)) := hn.comp measurable_subtypeVal
  rw [hd, Measure.volumeIoiPow]
  change ∫⁻ y : Ioi (0:ℝ), Φ ((y:ℝ) • (n : E3)) ∂_ = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hn2]
  exact lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r ^ 2) * Φ (r • (n : E3)))

/-- Homogeneity of degree `-3`. -/
def Hom3 (F : E3 → ℝ≥0∞) : Prop :=
  ∀ v : E3, v ≠ 0 → ∀ r : ℝ, r ≠ 0 → F (r • v) = ENNReal.ofReal ((|r| ^ 3)⁻¹) * F v

/-- The logarithmic density on `(1,2)`. -/
noncomputable def ell (y : ℝ) : ℝ≥0∞ := (Ioo (1:ℝ) 2).indicator (fun y => ENNReal.ofReal y⁻¹) y

theorem measurable_ell : Measurable ell := by
  unfold ell; exact (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal y⁻¹).indicator measurableSet_Ioo

theorem ell_le (y : ℝ) : ell y ≤ (Ioo (1:ℝ) 2).indicator (fun _ => 1) y := by
  unfold ell
  refine indicator_le_indicator' fun h => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ h.1.le)

theorem le_ell (y : ℝ) : (Ioo (1:ℝ) 2).indicator (fun _ => ENNReal.ofReal (1/2)) y ≤ ell y := by
  unfold ell
  refine indicator_le_indicator' fun h => ENNReal.ofReal_le_ofReal ?_
  rw [one_div]; exact inv_anti₀ (by linarith [h.1]) h.2.le

/-- The radial constant. -/
noncomputable def ellInt : ℝ≥0∞ := ∫⁻ y, ell y

theorem ellInt_ne_zero : ellInt ≠ 0 := by
  have := lintegral_mono (μ := volume) le_ell
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo] at this
  refine (lt_of_lt_of_le ?_ this).ne'
  norm_num

theorem ellInt_ne_top : ellInt ≠ ∞ := by
  have := lintegral_mono (μ := volume) ell_le
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo] at this
  refine (this.trans_lt ?_).ne
  norm_num

/-- A gauge turns the integral over the sphere into an integral over a shell. -/
theorem lintegral_gauge {F : E3 → ℝ≥0∞} (hF : Measurable F) (hh : Hom3 F) {g : E3 → ℝ}
    (hg : Measurable g) (hgh : ∀ (v : E3) (r : ℝ), 0 < r → g (r • v) = r * g v)
    (hg0 : ∀ᵐ n : S2 ∂(volume : Measure E3).toSphere, 0 < g n) :
    ∫⁻ v, F v * (ENNReal.ofReal (g v) * ell (g v))
      = ellInt * ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere := by
  have hm : Measurable fun v => F v * (ENNReal.ofReal (g v) * ell (g v)) :=
    hF.mul (hg.ennreal_ofReal.mul (measurable_ell.comp hg))
  rw [lintegral_polar hm, ← lintegral_const_mul' _ _ ellInt_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hg0] with n hn
  have hn0 : (n : E3) ≠ 0 := by
    intro h; have := n.2; rw [mem_sphere_zero_iff_norm, h] at this; simp at this
  have e : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) * (F (r • (n : E3)) *
      (ENNReal.ofReal (g (r • (n : E3))) * ell (g (r • (n : E3)))))
      = F n * (ENNReal.ofReal (g n) * ell (g n * r)) := by
    intro r hr
    have hr : 0 < r := hr
    rw [hgh _ _ hr, hh _ hn0 r hr.ne', mul_comm r, abs_of_pos hr]
    have : ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal ((r ^ 3)⁻¹) * F n *
        (ENNReal.ofReal (g n * r) * ell (g n * r)))
        = F n * ((ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((r ^ 3)⁻¹) * ENNReal.ofReal (g n * r))
          * ell (g n * r)) := by ring
    rw [this, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 4
    field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e]
  have h3 : ∫⁻ r in Ioi (0:ℝ), F n * (ENNReal.ofReal (g n) * ell (g n * r))
      = ∫⁻ r, F n * (ENNReal.ofReal (g n) * ell (g n * r)) := by
    refine setLIntegral_eq_of_support_subset ?_
    intro r hr
    by_contra h
    apply hr
    have : g n * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.1 h)
    have : ell (g n * r) = 0 := indicator_of_notMem (fun h => by linarith [h.1]) _
    simp [this]
  have hme : Measurable fun r => ell (g n * r) := measurable_ell.comp (measurable_const_mul _)
  rw [h3, lintegral_const_mul _ (hme.const_mul _), lintegral_const_mul _ hme,
    lintegral_scale measurable_ell hn, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul hn.le,
    mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul, mul_comm]
  rfl

/-- Great circles are null. -/
theorem ae_coord (i : Fin 3) : ∀ᵐ n : S2 ∂(volume : Measure E3).toSphere, (n : E3) i ≠ 0 := by
  have hc : Continuous fun n : S2 => (n : E3) i :=
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp continuous_subtypeVal
  have hm : MeasurableSet {n : S2 | (n : E3) i = 0} := hc.measurable (measurableSet_singleton 0)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [Measure.toSphere_apply' _ hm]
  set p : Submodule ℝ E3 := LinearMap.ker (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).toLinearMap
  have hp : p ≠ ⊤ := by
    intro h
    have : EuclideanSpace.single i (1:ℝ) ∈ p := h ▸ Submodule.mem_top
    simp [p] at this
  have h0 := Measure.addHaar_submodule (volume : Measure E3) p hp
  have hsub : Ioo (0:ℝ) 1 • ((↑) '' {n : S2 | (n : E3) i = 0} : Set E3) ⊆ p := by
    rintro _ ⟨r, -, _, ⟨n, hn, rfl⟩, rfl⟩
    exact p.smul_mem r hn
  rw [measure_mono_null hsub h0, mul_zero]

/-- The affine chart `(x, z) ↦ (x, 1, z)`. -/
theorem exists_chart : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ F : E3 → ℝ≥0∞, Measurable F → Hom3 F →
    ∫⁻ n : S2, F n ∂(volume : Measure E3).toSphere = C * ∫⁻ w : ℝ × ℝ, F (vec w.1 1 w.2) := by
  set K : ℝ≥0∞ := ∫⁻ y : ℝ, ell |y| with hK
  have hma : Measurable fun y : ℝ => ell |y| := measurable_ell.comp continuous_abs.measurable
  have hK0 : K ≠ 0 := by
    intro h
    apply ellInt_ne_zero
    have : ellInt ≤ K := lintegral_mono fun y => by
      by_cases hy : y ∈ Ioo (1:ℝ) 2
      · rw [abs_of_pos (by linarith [hy.1])]
      · rw [show ell y = 0 from indicator_of_notMem hy _]; exact zero_le
    exact le_antisymm (this.trans h.le) zero_le
  have hKt : K ≠ ∞ := by
    have : K ≤ ∫⁻ y : ℝ, (Icc (-2:ℝ) 2).indicator (fun _ => 1) y := by
      refine lintegral_mono fun y => (ell_le _).trans ?_
      by_cases hy : |y| ∈ Ioo (1:ℝ) 2
      · rw [indicator_of_mem hy, indicator_of_mem (abs_le.1 hy.2.le)]
      · rw [indicator_of_notMem hy]; exact zero_le
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc] at this
    exact (this.trans_lt (by norm_num)).ne
  refine ⟨K / ellInt, ENNReal.div_ne_zero.2 ⟨hK0, ellInt_ne_top⟩,
    ENNReal.div_ne_top hKt ellInt_ne_zero, fun F hF hh => ?_⟩
  have hc : Continuous fun v : E3 => |v 1| :=
    ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).continuous).abs
  have h1 := lintegral_gauge hF hh (g := fun v => |v 1|) hc.measurable
    (fun v r hr => by simp [abs_mul, abs_of_pos hr])
    (by filter_upwards [ae_coord 1] with n hn using abs_pos.2 hn)
  let b : OrthonormalBasis (Fin 3) ℝ E3 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (Equiv.swap 0 1)
  have hb : ∀ p : ℝ × (ℝ × ℝ), frame b p = vec p.2.1 p.1 p.2.2 := by
    intro p
    have b0 : b 0 = EuclideanSpace.single 1 1 := by simp [b]
    have b1 : b 1 = EuclideanSpace.single 0 1 := by simp [b]
    have b2 : b 2 = EuclideanSpace.single 2 1 := by
      simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_swap]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp
    rw [frame_apply, b0, b1, b2]
    ext i; fin_cases i <;> simp
  have hm : Measurable fun v : E3 => F v * (ENNReal.ofReal |v 1| * ell |v 1|) :=
    hF.mul (hc.measurable.ennreal_ofReal.mul (measurable_ell.comp hc.measurable))
  have h2 : ∫⁻ v : E3, F v * (ENNReal.ofReal |v 1| * ell |v 1|)
      = K * ∫⁻ w : ℝ × ℝ, F (vec w.1 1 w.2) := by
    rw [← (frame_mp b).lintegral_comp hm]
    have hm' : Measurable fun p : ℝ × (ℝ × ℝ) =>
        F (frame b p) * (ENNReal.ofReal |frame b p 1| * ell |frame b p 1|) :=
      hm.comp (frame b).continuous.measurable
    rw [Measure.volume_eq_prod, lintegral_prod _ hm'.aemeasurable, hK, ← lintegral_mul_const _ hma]
    refine lintegral_congr fun y => ?_
    simp only [hb, vec_one]
    by_cases hy : |y| ∈ Ioo (1:ℝ) 2
    swap
    · rw [show ell |y| = 0 from indicator_of_notMem hy _]; simp
    have hy0 : y ≠ 0 := by rintro rfl; have := hy.1; rw [abs_zero] at this; linarith
    have hpos : 0 < |y| := abs_pos.2 hy0
    have hmF : Measurable fun w : ℝ × ℝ => F (vec w.1 y w.2) :=
      hF.comp (continuous_vec continuous_fst continuous_const continuous_snd).measurable
    have hmF1 : Measurable fun w : ℝ × ℝ => F (vec w.1 1 w.2) :=
      hF.comp (continuous_vec continuous_fst continuous_const continuous_snd).measurable
    rw [lintegral_mul_const _ hmF, lintegral_scale2 hmF hy0]
    have h4 : ∀ w : ℝ × ℝ, F (vec (y • w).1 y (y • w).2)
        = ENNReal.ofReal ((|y| ^ 3)⁻¹) * F (vec w.1 1 w.2) := by
      intro w
      rw [← hh _ _ y hy0]
      · congr 1; ext i; fin_cases i <;> simp [vec]
      · intro h; have := congrArg (fun v : E3 => v 1) h; simp at this
    simp only [h4]
    rw [lintegral_const_mul _ hmF1]
    set I := ∫⁻ w : ℝ × ℝ, F (vec w.1 1 w.2)
    have : ENNReal.ofReal (y ^ 2) * (ENNReal.ofReal ((|y| ^ 3)⁻¹) * I) *
        (ENNReal.ofReal |y| * ell |y|)
        = (ENNReal.ofReal (y ^ 2) * ENNReal.ofReal ((|y| ^ 3)⁻¹) * ENNReal.ofReal |y|)
          * (ell |y| * I) := by ring
    rw [this, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have e : y ^ 2 * (|y| ^ 3)⁻¹ * |y| = 1 := by rw [← sq_abs]; field_simp
    rw [e]; simp
  rw [h2] at h1
  rw [ENNReal.div_eq_inv_mul, mul_assoc, h1, ← mul_assoc,
    ENNReal.inv_mul_cancel ellInt_ne_zero ellInt_ne_top, one_mul]

end PlaneSections
end

module

public import Mathlib

@[expose] public section

/-!
# Third moments of line integrals and collinear triples
-/

open MeasureTheory Set Topology
open scoped ENNReal

namespace PlaneSections

/-- The indicator of `z` lying strictly between `x` and `y`. -/
noncomputable def btw (x y z : ℝ) : ℝ≥0∞ := indicator (uIoo x y) 1 z

theorem measurable_btw : Measurable fun p : ℝ × ℝ × ℝ => btw p.1 p.2.1 p.2.2 := by
  have : (fun p : ℝ × ℝ × ℝ => btw p.1 p.2.1 p.2.2)
      = indicator {p : ℝ × ℝ × ℝ | p.2.2 ∈ uIoo p.1 p.2.1} 1 := by
    ext p; simp [btw, indicator]
  rw [this]
  refine measurable_one.indicator ?_
  simp only [uIoo, mem_Ioo]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

theorem btw_sum {x y z : ℝ} (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) :
    btw x y z + btw y z x + btw z x y = 1 := by
  simp only [btw, indicator, uIoo, mem_Ioo, Pi.one_apply]
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
    rcases lt_or_gt_of_ne h3 with c | c <;>
    first
    | (exfalso; linarith)
    | (simp [a, b, c, a.le, b.le, c.le, not_lt_of_gt a, not_lt_of_gt b, not_lt_of_gt c])

theorem lintegral_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (h : α → ℝ≥0∞) :
    ∫⁻ a, (f a + g a + h a) ∂μ = (∫⁻ a, f a ∂μ) + (∫⁻ a, g a ∂μ) + ∫⁻ a, h a ∂μ := by
  rw [← lintegral_add_left hf]
  exact lintegral_add_left (hf.add hg) h

/-- The cube of an integral on the line in terms of the outer two of three points. -/
theorem cube_lintegral {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) ^ 3 = 3 * ∫⁻ x, ∫⁻ y, f x * f y * ∫⁻ z, btw x y z * f z := by
  have hb := measurable_btw
  set F : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x y z => btw x y z * (f x * f y * f z) with hF
  have mF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2 := by
    simp only [hF]; exact hb.mul (by fun_prop)
  have e0 : (∫⁻ x, f x) ^ 3 = ∫⁻ x, ∫⁻ y, ∫⁻ z, f x * f y * f z := by
    have : ∀ x, ∫⁻ y, ∫⁻ z, f x * f y * f z = f x * ((∫⁻ y, f y) * ∫⁻ z, f z) := by
      intro x
      simp_rw [lintegral_const_mul _ hf, mul_assoc]
      rw [lintegral_const_mul _ (hf.mul_const _), lintegral_mul_const _ hf]
    simp_rw [this]
    rw [lintegral_mul_const _ hf]; ring
  have e1 : ∫⁻ x, ∫⁻ y, ∫⁻ z, f x * f y * f z
      = ∫⁻ x, ∫⁻ y, ∫⁻ z, (F x y z + F y z x + F z x y) := by
    refine lintegral_congr fun x => lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume x] with y hy
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume x, Measure.ae_ne volume y] with z hz hz'
    have := btw_sum (x := x) (y := y) (z := z) hy.symm hz'.symm hz.symm
    simp only [hF]
    calc _ = (btw x y z + btw y z x + btw z x y) * (f x * f y * f z) := by rw [this, one_mul]
      _ = _ := by ring
  have m1 : ∀ x y, Measurable fun z => F x y z := fun x y =>
    mF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have m2 : ∀ x y, Measurable fun z => F y z x := fun x y =>
    mF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have mm1 : Measurable fun p : ℝ × ℝ => ∫⁻ z, F p.1 p.2 z :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F q.1.1 q.1.2 q.2)
      (mF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2)))
  have mm2 : Measurable fun p : ℝ × ℝ => ∫⁻ z, F p.2 z p.1 :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F q.1.2 q.2 q.1.1)
      (mF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2, q.1.1)))
  have mm3 : Measurable fun p : ℝ × ℝ => ∫⁻ z, F z p.1 p.2 :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F q.2 q.1.1 q.1.2)
      (mF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1, q.1.2)))
  have e2 : ∫⁻ x, ∫⁻ y, ∫⁻ z, (F x y z + F y z x + F z x y)
      = (∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z) + (∫⁻ x, ∫⁻ y, ∫⁻ z, F y z x)
        + ∫⁻ x, ∫⁻ y, ∫⁻ z, F z x y := by
    have i1 : ∀ x y, ∫⁻ z, (F x y z + F y z x + F z x y)
        = (∫⁻ z, F x y z) + (∫⁻ z, F y z x) + ∫⁻ z, F z x y := by
      intro x y
      exact lintegral_add3 (m1 x y) (m2 x y) _
    simp_rw [i1]
    have i2 : ∀ x, ∫⁻ y, ((∫⁻ z, F x y z) + (∫⁻ z, F y z x) + ∫⁻ z, F z x y)
        = (∫⁻ y, ∫⁻ z, F x y z) + (∫⁻ y, ∫⁻ z, F y z x) + ∫⁻ y, ∫⁻ z, F z x y := by
      intro x
      have a1 : Measurable fun y => ∫⁻ z, F x y z := mm1.comp (measurable_const.prodMk measurable_id)
      have a2 : Measurable fun y => ∫⁻ z, F y z x := mm2.comp (measurable_const.prodMk measurable_id)
      exact lintegral_add3 a1 a2 _
    simp_rw [i2]
    exact lintegral_add3 mm1.lintegral_prod_right' mm2.lintegral_prod_right' _
  -- the three terms agree by exchanging the order of integration
  have s2 : ∫⁻ x, ∫⁻ y, ∫⁻ z, F y z x = ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z := by
    rw [lintegral_lintegral_swap mm2.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [lintegral_lintegral_swap]
    exact (mF.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (y, q.2, q.1))).aemeasurable
  have s3 : ∫⁻ x, ∫⁻ y, ∫⁻ z, F z x y = ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z := by
    have : ∀ x, ∫⁻ y, ∫⁻ z, F z x y = ∫⁻ z, ∫⁻ y, F z x y := by
      intro x
      rw [lintegral_lintegral_swap]
      exact (mF.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.2, x, q.1))).aemeasurable
    simp_rw [this]
    rw [lintegral_lintegral_swap]
    exact (Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => F q.1.2 q.1.1 q.2)
      (mF.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.1.1, q.2)))).aemeasurable
  rw [e0, e1, e2, s2, s3]
  have e3 : ∫⁻ x, ∫⁻ y, ∫⁻ z, F x y z = ∫⁻ x, ∫⁻ y, f x * f y * ∫⁻ z, btw x y z * f z := by
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    have : Measurable fun z => btw x y z * f z :=
      (hb.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul hf
    rw [← lintegral_const_mul _ this]
    refine lintegral_congr fun z => ?_
    simp only [hF]; ring
  rw [e3]; ring

/-- An integral over the interval between two points. -/
theorem lintegral_btw {f : ℝ → ℝ≥0∞} {x y : ℝ} (h : x ≠ y) :
    ∫⁻ z, btw x y z * f z
      = ENNReal.ofReal |y - x| * ∫⁻ s in Ioo (0:ℝ) 1, f ((1 - s) * x + s * y) := by
  have h1 : ∫⁻ z, btw x y z * f z = ∫⁻ z in uIoo x y, f z := by
    rw [← lintegral_indicator (by simp only [uIoo]; exact measurableSet_Ioo)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ uIoo x y <;> simp [btw, hz]
  have hne : y - x ≠ 0 := sub_ne_zero.2 h.symm
  have him : (fun s : ℝ => (1 - s) * x + s * y) '' Ioo 0 1 = uIoo x y := by
    have e : (fun s : ℝ => (1 - s) * x + s * y) = fun s => (y - x) * s + x := by ext s; ring
    rcases lt_or_gt_of_ne h with hxy | hxy
    · rw [e, uIoo_of_lt hxy, image_affine_Ioo (by linarith)]; congr 1 <;> ring
    · rw [uIoo_comm, uIoo_of_lt hxy]
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩
        constructor <;> nlinarith [hs.1, hs.2]
      · intro hz
        have hp : 0 < x - y := by linarith
        refine ⟨(x - z) / (x - y), ⟨div_pos (by linarith [hz.2]) hp,
          (div_lt_one hp).2 (by linarith [hz.1])⟩, ?_⟩
        simp only; field_simp; ring
  rw [h1, ← him, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => y - x) measurableSet_Ioo,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · intro s _
    have : HasDerivAt (fun s : ℝ => (1 - s) * x + s * y) (y - x) s := by
      have h1 := ((hasDerivAt_id s).const_sub 1).mul_const x
      have h2 := (hasDerivAt_id s).mul_const y
      exact (h1.add h2).congr_deriv (by ring)
    exact this.hasDerivWithinAt
  · intro s _ s' _ hss
    simp only at hss
    have : (s - s') * (y - x) = 0 := by linear_combination hss
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hne

/-- The line integral of `f` along the line at signed distance `r` in direction `θ`. -/
noncomputable def lineInt (f : ℝ × ℝ → ℝ≥0∞) (θ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, f (r * -Real.sin θ + x * Real.cos θ, r * Real.cos θ + x * Real.sin θ)

/-- The integral over collinear triples with fixed ratio. -/
noncomputable def triple (f : ℝ × ℝ → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ b, f a * f b * f ((1 - s) • a + s • b)

theorem polar_lintegral {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ρ in Ioi (0:ℝ),
      ENNReal.ofReal ρ * g (ρ * Real.cos θ, ρ * Real.sin θ) = ∫⁻ p, g p := by
  rw [← lintegral_comp_polarCoord_symm g]
  have : polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [this, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm']
  · refine lintegral_congr fun θ => lintegral_congr fun ρ => ?_
    simp [polarCoord_symm_apply]
  · have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • g (polarCoord.symm p) :=
      (measurable_fst.ennreal_ofReal).mul (hg.comp continuous_polarCoord_symm.measurable)
    exact this

/-- The polar formula with a signed radius. -/
theorem polar_signed {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ρ,
      ENNReal.ofReal |ρ| * g (ρ * Real.cos θ, ρ * Real.sin θ) = 2 * ∫⁻ p, g p := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |p.2| *
      g (p.2 * Real.cos p.1, p.2 * Real.sin p.1) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal |p.2|).mul
      (hg.comp (by fun_prop))
  have hsplit : ∀ θ : ℝ, ∫⁻ ρ, ENNReal.ofReal |ρ| * g (ρ * Real.cos θ, ρ * Real.sin θ)
      = (∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (ρ * Real.cos θ, ρ * Real.sin θ))
        + ∫⁻ ρ in Ioi (0:ℝ), ENNReal.ofReal ρ * g (-(ρ * Real.cos θ, ρ * Real.sin θ)) := by
    intro θ
    rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi]
    congr 1
    · refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      rw [abs_of_pos (mem_Ioi.1 hρ)]
    · rw [setLIntegral_congr Iio_ae_eq_Iic.symm]
      have hp : MeasurePreserving (fun x : ℝ => -x) := Measure.measurePreserving_neg volume
      have := hp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun ρ => ENNReal.ofReal |ρ| * g (ρ * Real.cos θ, ρ * Real.sin θ)) (Iio 0)
      rw [← this]
      have hs : (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 := by ext; simp
      rw [hs]
      refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
      simp only [abs_neg, abs_of_pos (mem_Ioi.1 hρ), Prod.neg_mk, neg_mul]
  simp_rw [hsplit]
  have m1 : Measurable fun θ : ℝ => ∫⁻ ρ in Ioi (0:ℝ),
      ENNReal.ofReal ρ * g (ρ * Real.cos θ, ρ * Real.sin θ) :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal p.2 *
      g (p.2 * Real.cos p.1, p.2 * Real.sin p.1))
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.2).mul (hg.comp (by fun_prop)))
  rw [lintegral_add_left m1, polar_lintegral hg, polar_lintegral (g := fun p => g (-p))
    (hg.comp measurable_neg), lintegral_neg_eq_self, two_mul]

/-- Rotation of the plane preserves area. -/
theorem lintegral_rot {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) (θ : ℝ) :
    ∫⁻ r, ∫⁻ x, g (r * -Real.sin θ + x * Real.cos θ, r * Real.cos θ + x * Real.sin θ)
      = ∫⁻ p, g p := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := Matrix.toLin (Module.Basis.finTwoProd ℝ)
    (Module.Basis.finTwoProd ℝ) !![-Real.sin θ, Real.cos θ; Real.cos θ, Real.sin θ]
  have hdet : LinearMap.det T = -1 := by
    simp only [T, LinearMap.det_toLin, Matrix.det_fin_two_of]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hT : ∀ p : ℝ × ℝ, T p = (p.1 * -Real.sin θ + p.2 * Real.cos θ,
      p.1 * Real.cos θ + p.2 * Real.sin θ) := by
    intro p
    simp only [T, Matrix.toLin_finTwoProd_apply]
    ext <;> simp <;> ring
  have hmp : MeasurePreserving T (volume : Measure (ℝ × ℝ)) volume := by
    refine ⟨(LinearMap.continuous_of_finiteDimensional T).measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hdet]; norm_num), hdet]
    simp
  rw [← hmp.lintegral_comp hg, Measure.volume_eq_prod, lintegral_prod (fun p => g (T p))
    (hg.comp hmp.measurable).aemeasurable]
  simp only [hT]

/-- The third moments of all line integrals over a pencil of directions, as an integral over
collinear triples. -/
theorem pencil {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r, lineInt f θ r ^ 3
      = 6 * ∫⁻ s in Ioo (0:ℝ) 1, triple f s := by
  set G : ℝ × ℝ → ℝ × ℝ → ℝ≥0∞ := fun a b =>
    ∫⁻ s in Ioo (0:ℝ) 1, f a * f b * f ((1 - s) • a + s • b) with hG
  have mG3 : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ =>
      f q.1.1 * f q.1.2 * f ((1 - q.2) • q.1.1 + q.2 • q.1.2) :=
    ((hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))).mul (hf.comp (by fun_prop))
  have mG : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => G q.1 q.2 := mG3.lintegral_prod_right'
  set H : ℝ → ℝ × ℝ → ℝ≥0∞ := fun θ p =>
    ∫⁻ ρ, ENNReal.ofReal |ρ| * G p (p + (ρ * Real.cos θ, ρ * Real.sin θ)) with hH
  have mH3 : Measurable fun q : (ℝ × (ℝ × ℝ)) × ℝ => ENNReal.ofReal |q.2| *
      G q.1.2 (q.1.2 + (q.2 * Real.cos q.1.1, q.2 * Real.sin q.1.1)) :=
    (by fun_prop : Measurable fun q : (ℝ × (ℝ × ℝ)) × ℝ => ENNReal.ofReal |q.2|).mul
      (mG.comp (f := fun q : (ℝ × (ℝ × ℝ)) × ℝ =>
        (q.1.2, q.1.2 + (q.2 * Real.cos q.1.1, q.2 * Real.sin q.1.1))) (by fun_prop))
  have mH : Measurable fun q : ℝ × (ℝ × ℝ) => H q.1 q.2 := mH3.lintegral_prod_right'
  have key : ∀ θ, ∫⁻ r, lineInt f θ r ^ 3 = 3 * ∫⁻ p, H θ p := by
    intro θ
    have mHθ : Measurable (H θ) := mH.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_rot mHθ θ]
    set P : ℝ → ℝ → ℝ × ℝ := fun r x =>
      (r * -Real.sin θ + x * Real.cos θ, r * Real.cos θ + x * Real.sin θ) with hP
    have mP : ∀ r, Measurable (P r) := by intro r; simp only [hP]; fun_prop
    have mHP : Measurable fun q : ℝ × ℝ => H θ (P q.1 q.2) :=
      mHθ.comp (by simp only [hP]; fun_prop)
    rw [← lintegral_const_mul _ mHP.lintegral_prod_right']
    refine lintegral_congr fun r => ?_
    have hφ : Measurable fun x => f (P r x) := hf.comp (mP r)
    change (∫⁻ x, f (P r x)) ^ 3 = _
    rw [cube_lintegral hφ]
    congr 1
    refine lintegral_congr fun x => ?_
    have h1 : ∀ y, f (P r x) * f (P r y) * ∫⁻ z, btw x y z * f (P r z)
        = ENNReal.ofReal |y - x| * G (P r x) (P r y) := by
      intro y
      by_cases hxy : x = y
      · subst hxy; simp [btw]
      · rw [lintegral_btw hxy, mul_left_comm]
        congr 1
        have m2 : Measurable fun s : ℝ => f (P r ((1 - s) * x + s * y)) := hφ.comp (by fun_prop)
        rw [← lintegral_const_mul _ m2]
        refine lintegral_congr fun s => ?_
        congr 2
        simp only [hP]
        ext <;> simp <;> ring
    simp_rw [h1]
    rw [← lintegral_add_right_eq_self _ x]
    simp only [hH]
    refine lintegral_congr fun ρ => ?_
    rw [add_sub_cancel_right]
    congr 2
    simp only [hP]
    ext <;> simp <;> ring
  simp_rw [key]
  rw [lintegral_const_mul _ mH.lintegral_prod_right', lintegral_lintegral_swap mH.aemeasurable]
  have h2 : ∀ p, ∫⁻ θ in Ioo (-Real.pi) Real.pi, H θ p = 2 * ∫⁻ b, G p b := by
    intro p
    have m3 : Measurable fun q => G p (p + q) :=
      mG.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    rw [polar_signed (g := fun q => G p (p + q)) m3, lintegral_add_left_eq_self]
  simp_rw [h2]
  rw [lintegral_const_mul _ mG.lintegral_prod_right', ← mul_assoc]
  have h3 : ∫⁻ a, ∫⁻ b, G a b = ∫⁻ s in Ioo (0:ℝ) 1, triple f s := by
    have h4 : ∀ a, ∫⁻ b, G a b = ∫⁻ s in Ioo (0:ℝ) 1, ∫⁻ b,
        f a * f b * f ((1 - s) • a + s • b) := by
      intro a
      simp only [hG]
      rw [lintegral_lintegral_swap]
      exact (mG3.comp (f := fun q : (ℝ × ℝ) × ℝ => ((a, q.1), q.2)) (by fun_prop)).aemeasurable
    simp_rw [h4]
    rw [lintegral_lintegral_swap]
    · rfl
    · exact (Measurable.lintegral_prod_right' (f := fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        f q.1.1 * f q.2 * f ((1 - q.1.2) • q.1.1 + q.1.2 • q.2))
        (mG3.comp (f := fun q : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) => ((q.1.1, q.2), q.1.2))
          (by fun_prop))).aemeasurable
  rw [h3]; norm_num

end PlaneSections
end

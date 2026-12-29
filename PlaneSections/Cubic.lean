module

public import Mathlib
public import PlaneSections.Functional
public import PlaneSections.Triple
public import PlaneSections.Group

@[expose] public section

/-!
# The third moment

For a measurable family `ℓ` of lines and a finite measure `ρ` on its parameter space, let
`planeMeasure ℓ ρ` be the distribution of the normal of a plane which is parallel to a line drawn from
`ρ` and is otherwise uniformly distributed. The third moment averaged over `planeMeasure ℓ ρ` is admissible of degree seven, and the
spherical measure is of this form.
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- Rotation of an orthonormal basis about its last vector. -/
theorem exists_rotated (b : OrthonormalBasis (Fin 3) ℝ E3) (θ : ℝ) :
    ∃ c : OrthonormalBasis (Fin 3) ℝ E3, c 0 = -Real.sin θ • b 0 + Real.cos θ • b 1 ∧
      c 1 = Real.cos θ • b 0 + Real.sin θ • b 1 ∧ c 2 = b 2 := by
  have h' := fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  let v : Fin 3 → E3 := ![-Real.sin θ • b 0 + Real.cos θ • b 1,
    Real.cos θ • b 0 + Real.sin θ • b 1, b 2]
  have hsc := Real.sin_sq_add_cos_sq θ
  have e : ∀ x y z w : ℝ, ⟪x • b 0 + y • b 1, z • b 0 + w • b 1⟫ = x * z + y * w := by
    intro x y z w
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h']
    simp [mul_comm]
  have e2 : ∀ x y : ℝ, ⟪x • b 0 + y • b 1, b 2⟫ = 0 := by
    intro x y; simp only [inner_add_left, inner_smul_left, h']; simp
  have e3 : ∀ x y : ℝ, ⟪b 2, x • b 0 + y • b 1⟫ = 0 := by
    intro x y; simp only [inner_add_right, inner_smul_right, h']; simp
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · refine (e _ _ _ _).trans (Eq.trans ?_ (ite_eq_left rfl).symm); linear_combination hsc
    · refine (e _ _ _ _).trans (Eq.trans ?_ (ite_eq_right (by decide)).symm); ring
    · exact (e2 _ _).trans (ite_eq_right (by decide)).symm
    · refine (e _ _ _ _).trans (Eq.trans ?_ (ite_eq_right (by decide)).symm); ring
    · refine (e _ _ _ _).trans (Eq.trans ?_ (ite_eq_left rfl).symm); linear_combination hsc
    · exact (e2 _ _).trans (ite_eq_right (by decide)).symm
    · exact (e3 _ _).trans (ite_eq_right (by decide)).symm
    · exact (e3 _ _).trans (ite_eq_right (by decide)).symm
    · exact (h' 2 2).trans rfl
  refine ⟨OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge, ?_, ?_, ?_⟩ <;>
  simp [v]

/-- Coordinates in an orthonormal basis, with the last coordinate separated. -/
noncomputable def pframe (b : OrthonormalBasis (Fin 3) ℝ E3) : PL ≃L[ℝ] E3 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans (frame b)

theorem pframe_apply (b : OrthonormalBasis (Fin 3) ℝ E3) (p : PL) :
    pframe b p = p.1.1 • b 0 + p.1.2 • b 1 + p.2 • b 2 := rfl

theorem pframe_real (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set E3) :
    volume.real (pframe b ⁻¹' K) = volume.real K := by
  have h : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
    volume_preserving_prodAssoc
  rw [← frame_real b K, Measure.real, Measure.real, ← h.measure_preimage_equiv (frame b ⁻¹' K)]
  rfl

/-- Section areas of planes through a fixed line are line integrals of the fibre length. -/
theorem section_line {K : Set E3} (hK : IsCompact K) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (θ r : ℝ) : ENNReal.ofReal (sectionArea K (-Real.sin θ • b 0 + Real.cos θ • b 1) r)
      = lineInt (fib (pframe b ⁻¹' K)) θ r := by
  obtain ⟨c, c0, c1, c2⟩ := exists_rotated b θ
  have hc : IsCompact (frame c ⁻¹' K) := (frame c).toHomeomorph.isCompact_preimage.2 hK
  rw [← c0, sectionArea_frame, ofReal_area hc, Measure.volume_eq_prod,
    Measure.prod_apply (isCompact_slice hc r).measurableSet, lineInt]
  refine lintegral_congr fun x => ?_
  rw [fib]
  congr 1
  ext z
  simp only [mem_preimage, slice, fibre, mem_ofPred_eq, frame_apply, pframe_apply, c0, c1, c2]
  have : r • (-Real.sin θ • b 0 + Real.cos θ • b 1) + x • (Real.cos θ • b 0 + Real.sin θ • b 1)
      + z • b 2 = (r * -Real.sin θ + x * Real.cos θ) • b 0
      + (r * Real.cos θ + x * Real.sin θ) • b 1 + z • b 2 := by module
  rw [this]

/-- The third moments over the planes parallel to a line, as an integral of triples. -/
theorem pencil_moment {K : Set E3} (hK : IsCompact K) (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, dirMoment 3 K (-Real.sin θ • b 0 + Real.cos θ • b 1)
      = 6 * ∫⁻ s in Ioo (0:ℝ) 1, triple (fib (pframe b ⁻¹' K)) s := by
  have hc : IsCompact (pframe b ⁻¹' K) := (pframe b).toHomeomorph.isCompact_preimage.2 hK
  rw [← pencil (measurable_fib hc.measurableSet)]
  refine lintegral_congr fun θ => lintegral_congr fun r => ?_
  rw [← section_line hK, ← ENNReal.ofReal_pow (sectionArea_nonneg _ _ _)]
  exact congrArg ENNReal.ofReal (Real.rpow_ofNat _ 3)

theorem measurable_triple {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (triple f) := by
  unfold triple
  refine Measurable.lintegral_prod_right'
    (f := fun q : ℝ × (ℝ × ℝ) => ∫⁻ b, f q.2 * f b * f ((1 - q.1) • q.2 + q.1 • b)) ?_
  refine Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      f q.1.2 * f q.2 * f ((1 - q.1.1) • q.1.2 + q.1.1 • q.2)) ?_
  have h1 : Measurable fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2 := by fun_prop
  have h2 : Measurable fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => (1 - q.1.1) • q.1.2 + q.1.1 • q.2 :=
    (by fun_prop : Continuous fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
      (1 - q.1.1) • q.1.2 + q.1.1 • q.2).measurable
  exact ((hf.comp h1).mul (hf.comp measurable_snd)).mul (hf.comp h2)

/-- Equal volume inequality for the planes parallel to a line. -/
theorem pencil_mid {K L : Set E3} (hK : Body K) (hL : Body L) (hV : volume.real K = volume.real L)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    let Ψ := fun X : Set E3 => ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      dirMoment 3 X (-Real.sin θ • b 0 + Real.cos θ • b 1)
    (Ψ K + Ψ L) / 2 ≤ Ψ (mix (1/2) K L) ∧
      (Ψ K ≠ ∞ → Ψ L ≠ ∞ → volume.real K < volume.real (mix (1/2) K L) →
        (Ψ K + Ψ L) / 2 < Ψ (mix (1/2) K L)) := by
  intro Ψ
  have hM := hK.mix hL (t := 1/2) (by norm_num) (by norm_num)
  have hK' := hK.preimage (pframe b)
  have hL' := hL.preimage (pframe b)
  have hM' := hM.preimage (pframe b)
  have mK := measurable_triple (measurable_fib hK'.compact.measurableSet)
  have key := fun s (hs : s ∈ Ioo (0:ℝ) 1) => triple_mid hK' hL'
    ((pframe_real b K).trans (hV.trans (pframe_real b L).symm)) hs.1.le hs.2.le
  rw [← mix_preimage, pframe_real, pframe_real] at key
  set A := fun X : Set E3 => ∫⁻ s in Ioo (0:ℝ) 1, triple (fib (pframe b ⁻¹' X)) s with hA
  have e : ∀ {X}, Body X → Ψ X = 6 * A X := fun hX => pencil_moment hX.compact b
  have e2 : (Ψ K + Ψ L) / 2 = 6 * ∫⁻ s in Ioo (0:ℝ) 1,
      (triple (fib (pframe b ⁻¹' K)) s + triple (fib (pframe b ⁻¹' L)) s) / 2 := by
    rw [e hK, e hL, ← mul_add]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp), lintegral_add_left mK, mul_assoc]
  constructor
  · rw [e2, e hM]
    exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs => (key s hs).1)
  · intro fK fL hgt
    have hfin : (Ψ K + Ψ L) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨fK, fL⟩) two_ne_zero
    rw [e2] at hfin ⊢
    rw [e hM]
    refine ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) ?_
    refine lintegral_strict_mono (by simp [Measure.restrict_eq_zero])
      (measurable_triple (measurable_fib hM'.compact.measurableSet)).aemeasurable
      (fun h => hfin (by rw [h]; simp)) ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun s hs => (key s hs).2 hgt)

/-- An orthonormal pair extends to an orthonormal basis. -/
theorem exists_basis_pair {u w : E3} (h : Orthonormal ℝ ![u, w]) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = u ∧ b 1 = w := by
  have h' := fun i j => orthonormal_iff_ite.1 h i j
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict ![u, w, 0]) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h' 0 0
    · exact h' 0 1
    · exact h' 1 0
    · exact h' 1 1
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp), hb 1 (by simp)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable family of oriented lines, each given by an orthonormal basis `u ω, w ω` of the
orthogonal plane. -/
structure LineFamily (Ω : Type*) [MeasurableSpace Ω] where
  /-- first vector -/
  u : Ω → E3
  /-- second vector -/
  w : Ω → E3
  mu : Measurable u
  mw : Measurable w
  on : ∀ ω, Orthonormal ℝ ![u ω, w ω]

variable (ℓ : LineFamily Ω)

/-- The normals of the planes parallel to a given line. -/
noncomputable def normal (p : Ω × ℝ) : S2 :=
  ⟨-Real.sin p.2 • ℓ.u p.1 + Real.cos p.2 • ℓ.w p.1, by
    obtain ⟨b, h0, h1⟩ := exists_basis_pair (ℓ.on p.1)
    obtain ⟨c, c0, -, -⟩ := exists_rotated b p.2
    rw [← h0, ← h1, ← c0]; simp⟩

theorem measurable_normal : Measurable (normal ℓ) := by
  refine Measurable.subtype_mk ?_
  have h1 := ℓ.mu.comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
  have h2 := ℓ.mw.comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
  have h3 : Measurable fun p : Ω × ℝ => -Real.sin p.2 := by fun_prop
  have h4 : Measurable fun p : Ω × ℝ => Real.cos p.2 := by fun_prop
  exact (h3.smul h1).add (h4.smul h2)

/-- Choose a line according to `ρ`, then a plane containing it uniformly; `planeMeasure ℓ ρ` is the
distribution of the normal of this plane. -/
noncomputable def planeMeasure (ρ : Measure Ω) : Measure S2 :=
  (ρ.prod (volume.restrict (Ioo (-Real.pi) Real.pi))).map (normal ℓ)

instance (ρ : Measure Ω) [IsFiniteMeasure ρ] : IsFiniteMeasure (planeMeasure ℓ ρ) := by
  unfold planeMeasure; infer_instance

theorem lintegral_planeMeasure (ρ : Measure Ω) [IsFiniteMeasure ρ] {F : S2 → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ n, F n ∂planeMeasure ℓ ρ
      = ∫⁻ g, (∫⁻ θ in Ioo (-Real.pi) Real.pi, F (normal ℓ (g, θ))) ∂ρ := by
  rw [planeMeasure, lintegral_map hF (measurable_normal ℓ),
    lintegral_prod (fun p => F (normal ℓ p)) (hF.comp (measurable_normal ℓ)).aemeasurable]

theorem planeMeasure_ne_zero {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) :
    planeMeasure ℓ ρ ≠ 0 := by
  intro h
  have h1 := lintegral_planeMeasure ℓ ρ (F := fun _ => 1) measurable_const
  rw [h] at h1
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo] at h1
  have h2 := mul_eq_zero.1 h1.symm
  rcases h2 with h2 | h2
  · rw [ENNReal.ofReal_eq_zero] at h2
    linarith [Real.pi_pos]
  · exact hρ (Measure.measure_univ_eq_zero.1 h2)

/-- **The third moment is admissible of degree seven** for every measure on planes obtained by
choosing a line and then a uniformly distributed plane containing it. -/
theorem admissible_cubic {ρ : Measure Ω} [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) :
    Admissible (avgMoment (planeMeasure ℓ ρ) 3) (1 + 2 * 3) := by
  have h3 : (0:ℝ) < 3 := by norm_num
  set Φ := fun (X : Set E3) (g : Ω) =>
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, dirMoment 3 X (normal ℓ (g, θ)) with hΦ
  have eΦ : ∀ {X}, Body X → avgE (planeMeasure ℓ ρ) 3 X = ∫⁻ g, Φ X g ∂ρ := fun hX =>
    lintegral_planeMeasure ℓ ρ (measurable_dirMoment hX.compact.measurableSet 3)
  have mΦ : ∀ {X}, Body X → Measurable (Φ X) := fun hX =>
    Measurable.lintegral_prod_right'
      (f := fun p : Ω × ℝ => dirMoment 3 _ (normal ℓ p))
      ((measurable_dirMoment hX.compact.measurableSet 3).comp (measurable_normal ℓ))
  have fΦ : ∀ {X}, Body X → ∀ g, Φ X g ≠ ∞ := by
    intro X hX g
    obtain ⟨M, hM, hle⟩ := dirMoment_bound h3 hX.compact
    refine ((lintegral_mono fun θ => hle (normal ℓ (g, θ))).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hM.lt_top (measure_lt_top _ _)
  have key : ∀ {K L : Set E3}, Body K → Body L → volume.real K = volume.real L → ∀ g,
      (Φ K g + Φ L g) / 2 ≤ Φ (mix (1/2) K L) g ∧
      (volume.real K < volume.real (mix (1/2) K L) →
        (Φ K g + Φ L g) / 2 < Φ (mix (1/2) K L) g) := by
    intro K L hK hL hV g
    obtain ⟨b, h0, h1⟩ := exists_basis_pair (ℓ.on g)
    have h := pencil_mid hK hL hV b
    have e : ∀ (X : Set E3) (θ : ℝ), dirMoment 3 X (-Real.sin θ • b 0 + Real.cos θ • b 1)
        = dirMoment 3 X (normal ℓ (g, θ)) := by
      intro X θ; rw [h0, h1]; rfl
    simp only [e] at h
    exact ⟨h.1, h.2 (fΦ hK g) (fΦ hL g)⟩
  have hsum : ∀ {K L : Set E3}, Body K → Body L →
      (avgE (planeMeasure ℓ ρ) 3 K + avgE (planeMeasure ℓ ρ) 3 L) / 2
        = ∫⁻ g, (Φ K g + Φ L g) / 2 ∂ρ := by
    intro K L hK hL
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp), lintegral_add_left (mΦ hK), eΦ hK, eΦ hL]
  refine admissible_of_mid h3 (planeMeasure_ne_zero ℓ hρ) ?_ ?_
  · intro K L hK hL hV
    rw [hsum hK hL, eΦ (hK.mix hL (by norm_num) (by norm_num))]
    exact lintegral_mono fun g => (key hK hL hV g).1
  · intro K L hK hL hV hgt
    have hM := hK.mix hL (t := 1/2) (by norm_num) (by norm_num)
    have hfin : (avgE (planeMeasure ℓ ρ) 3 K + avgE (planeMeasure ℓ ρ) 3 L) / 2 ≠ ∞ :=
      ENNReal.div_ne_top (ENNReal.add_ne_top.2
        ⟨avgE_ne_top h3 hK.compact, avgE_ne_top h3 hL.compact⟩) two_ne_zero
    rw [hsum hK hL] at hfin ⊢
    rw [eΦ hM]
    exact lintegral_strict_mono hρ (mΦ hM).aemeasurable hfin
      (Filter.Eventually.of_forall fun g => (key hK hL hV g).2 hgt)

/-- The lines spanned by the vectors `g⁻¹ e₂`. -/
noncomputable def orbit : LineFamily O3 where
  u g := rot g⁻¹ (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  w g := rot g⁻¹ (EuclideanSpace.basisFun (Fin 3) ℝ 1)
  mu := (continuous_rot continuous_inv continuous_const).measurable
  mw := (continuous_rot continuous_inv continuous_const).measurable
  on g := by
    have h' := fun i j => orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact (inner_rot _ _ _).trans (h' 0 0)
    · exact (inner_rot _ _ _).trans (h' 0 1)
    · exact (inner_rot _ _ _).trans (h' 1 0)
    · exact (inner_rot _ _ _).trans (h' 1 1)

theorem normal_orbit (g : O3) (θ : ℝ) : normal orbit (g, θ) = act g⁻¹ (normal orbit (1, θ)) := by
  apply Subtype.ext
  simp only [normal, orbit, act, inv_one, rot_one, map_add, map_smul]

/-- The spherical measure arises from the Haar measure on `O(3)`. -/
theorem toSphere_eq : (volume : Measure E3).toSphere
    = planeMeasure orbit (((volume : Measure E3).toSphere univ * (ENNReal.ofReal (2 * Real.pi))⁻¹)
      • haarO) := by
  set σ := (volume : Measure E3).toSphere
  set P := ENNReal.ofReal (2 * Real.pi)
  have hP : P ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hP' : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hC : σ univ * P⁻¹ ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.2 hP)
  have hfin : IsFiniteMeasure ((σ univ * P⁻¹) • haarO) := Measure.smul_finite _ hC
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hj : Measurable fun p : O3 × ℝ => F (normal orbit p) := hF.comp (measurable_normal orbit)
  rw [lintegral_planeMeasure _ _ hF, lintegral_smul_measure, smul_eq_mul,
    lintegral_lintegral_swap hj.aemeasurable]
  have h : ∀ θ, σ univ * ∫⁻ g, F (normal orbit (g, θ)) ∂haarO = ∫⁻ x, F x ∂σ :=
    fun θ => by
      rw [lintegral_congr fun g => congrArg F (normal_orbit g θ)]
      exact (lintegral_sphere hF _).symm
  rw [mul_comm (σ univ), mul_assoc, ← lintegral_const_mul' _ _ (measure_ne_top σ univ)]
  simp only [h, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm (∫⁻ x, F x ∂σ), ← mul_assoc,
    ENNReal.inv_mul_cancel hP hP', one_mul]

theorem admissible_sphere_three :
    Admissible (avgMoment (volume : Measure E3).toSphere 3) (1 + 2 * 3) := by
  set σ := (volume : Measure E3).toSphere
  have hP : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hC : σ univ * (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.2 hP)
  have hfin : IsFiniteMeasure ((σ univ * (ENNReal.ofReal (2 * Real.pi))⁻¹) • haarO) :=
    Measure.smul_finite _ hC
  rw [show σ = _ from toSphere_eq]
  refine admissible_cubic orbit fun h => ?_
  have h1 := toSphere_eq
  rw [h] at h1
  apply (Measure.toSphere_ne_zero (volume : Measure E3))
  rw [h1]
  simp [planeMeasure]

end PlaneSections
end

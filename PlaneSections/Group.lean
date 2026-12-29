module

public import Mathlib
public import PlaneSections.Frame

@[expose] public section

/-!
# Averages over the sphere as averages over the orthogonal group
-/

open MeasureTheory Set Module Topology Metric Matrix
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- The orthogonal group `O(3)`. -/
abbrev O3 := Matrix.unitaryGroup (Fin 3) ℝ

/-- The unit sphere. -/
noncomputable abbrev S2 := sphere (0 : E3) 1

instance : BorelSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (BorelSpace (Fin 3 → Fin 3 → ℝ))
instance : SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 3 → Fin 3 → ℝ))
instance : SecondCountableTopology O3 := TopologicalSpace.Subtype.secondCountableTopology _
instance : BorelSpace O3 := Subtype.borelSpace _

/-- The linear map of a matrix. -/
noncomputable def rot (g : O3) : E3 →L[ℝ] E3 := toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) g.1

theorem rot_mul (g h : O3) (x : E3) : rot (g * h) x = rot g (rot h x) := by
  simp only [rot, Submonoid.coe_mul, map_mul]; rfl

theorem rot_one (x : E3) : rot 1 x = x := by
  simp only [rot, OneMemClass.coe_one, map_one]; rfl

theorem inner_rot (g : O3) (x y : E3) : ⟪rot g x, rot g y⟫ = ⟪x, y⟫ := by
  have h : star (rot g) * rot g = 1 := by
    rw [rot, ← map_star, ← map_mul, (Unitary.mem_iff.1 g.2).1, map_one]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  have := congrArg (fun T : E3 →L[ℝ] E3 => T y) h
  change star (rot g) (rot g y) = y at this
  rw [this]

theorem norm_rot (g : O3) (x : E3) : ‖rot g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_rot]

/-- The isometry of an orthogonal matrix. -/
noncomputable def rotE (g : O3) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rot g
  invFun := rot g⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by rw [← rot_mul, inv_mul_cancel, rot_one]
  right_inv x := by rw [← rot_mul, mul_inv_cancel, rot_one]
  norm_map' := norm_rot g

/-- The action on the sphere. -/
noncomputable def act (g : O3) (x : S2) : S2 := ⟨rot g x, by simp [norm_rot]⟩

theorem act_mul (g h : O3) (x : S2) : act (g * h) x = act g (act h x) :=
  Subtype.ext (rot_mul g h x)

theorem continuous_toCLM : Continuous fun q : Matrix (Fin 3) (Fin 3) ℝ × E3 =>
    toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) q.1 q.2 := continuous_uncurry_toEuclideanCLM

theorem continuous_rot {X : Type*} [TopologicalSpace X] {g : X → O3} {f : X → E3}
    (hg : Continuous g) (hf : Continuous f) : Continuous fun p => rot (g p) (f p) := by
  have h1 : Continuous fun p => ((g p).1, f p) := (continuous_subtypeVal.comp hg).prodMk hf
  have h3 := continuous_toCLM.comp h1
  exact h3

theorem continuous_act : Continuous fun p : O3 × S2 => act p.1 p.2 := by
  have h : Continuous fun p : O3 × S2 => rot p.1 (p.2 : E3) :=
    continuous_rot continuous_fst (continuous_subtypeVal.comp continuous_snd)
  exact h.subtype_mk _

theorem exists_act (x y : S2) : ∃ g : O3, act g x = y := by
  obtain ⟨b, hb⟩ := exists_basis (n := (x : E3)) (by simp)
  obtain ⟨c, hc⟩ := exists_basis (n := (y : E3)) (by simp)
  set φ : E3 ≃ₗᵢ[ℝ] E3 := b.equiv c (Equiv.refl _)
  have hφ : φ x = y := by rw [← hb, ← hc]; simp [φ]
  set U := Unitary.linearIsometryEquiv.symm φ
  have hU : ∀ z, (U : E3 →L[ℝ] E3) z = φ z := fun z => rfl
  set e := toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have he : e (e.symm U.1) = U.1 := e.apply_symm_apply _
  have hA : e.symm U.1 ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    apply EquivLike.injective e
    rw [map_mul, map_star, he, map_one, (Unitary.mem_iff.1 U.2).2]
  refine ⟨⟨e.symm U.1, hA⟩, Subtype.ext ?_⟩
  change e (e.symm U.1) (x : E3) = y
  rw [he, hU, hφ]

theorem toSphere_act (g : O3) {s : Set S2} (hs : MeasurableSet s) :
    (volume : Measure E3).toSphere (act g ⁻¹' s) = (volume : Measure E3).toSphere s := by
  have hm : Measurable (act g) :=
    (continuous_act.comp (Continuous.prodMk_right g)).measurable
  rw [Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have e : (Ioo (0:ℝ) 1 • ((↑) '' (act g ⁻¹' s) : Set E3))
      = rotE g ⁻¹' (Ioo (0:ℝ) 1 • ((↑) '' s : Set E3)) := by
    ext z
    simp only [Set.mem_smul, mem_image, mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨act g x, hx, rfl⟩, (map_smul (rotE g) r (x : E3)).symm⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨act g⁻¹ y, ?_, rfl⟩, ?_⟩
      · rw [← act_mul, mul_inv_cancel]
        rwa [show act 1 y = y from Subtype.ext (rot_one _)]
      · apply (rotE g).injective
        rw [map_smul, ← h]
        congr 1
        exact (rotE g).apply_symm_apply _
  rw [e]
  exact (rotE g).measurePreserving.measure_preimage_equiv (f := (rotE g).toMeasurableEquiv) _

/-- The invariant probability measure on `O(3)`. -/
noncomputable def haarO : Measure O3 := Measure.haarMeasure ⊤

instance : haarO.IsHaarMeasure := by unfold haarO; infer_instance
theorem haarO_univ : haarO univ = 1 := by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts O3))
  simpa [haarO] using this
instance : IsProbabilityMeasure haarO := ⟨haarO_univ⟩

/-- Averages over the sphere are averages over orbits of `O(3)`. -/
theorem lintegral_sphere {F : S2 → ℝ≥0∞} (hF : Measurable F) (x0 : S2) :
    ∫⁻ x, F x ∂(volume : Measure E3).toSphere
      = (volume : Measure E3).toSphere univ * ∫⁻ g, F (act g⁻¹ x0) ∂haarO := by
  set σ := (volume : Measure E3).toSphere
  have hj : Measurable fun p : O3 × S2 => F (act p.1⁻¹ p.2) :=
    hF.comp (continuous_act.comp ((continuous_inv.comp continuous_fst).prodMk
      continuous_snd)).measurable
  have h1 : ∀ g : O3, ∫⁻ x, F (act g x) ∂σ = ∫⁻ x, F x ∂σ := by
    intro g
    have hm : Measurable (act g) :=
      (continuous_act.comp (Continuous.prodMk_right g)).measurable
    have : σ.map (act g) = σ := by
      ext s hs; rw [Measure.map_apply hm hs]; exact toSphere_act g hs
    rw [← lintegral_map hF hm, this]
  have h2 : ∀ x : S2, ∫⁻ g, F (act g⁻¹ x) ∂haarO = ∫⁻ g, F (act g⁻¹ x0) ∂haarO := by
    intro x
    obtain ⟨k, rfl⟩ := exists_act x0 x
    rw [← lintegral_mul_left_eq_self (μ := haarO) (fun g => F (act g⁻¹ (act k x0))) k]
    refine lintegral_congr fun g => ?_
    rw [← act_mul]; congr 2; group
  calc ∫⁻ x, F x ∂σ = ∫⁻ g, ∫⁻ x, F (act g⁻¹ x) ∂σ ∂haarO := by
        simp only [h1, lintegral_const, haarO_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ g, F (act g⁻¹ x) ∂haarO ∂σ := lintegral_lintegral_swap hj.aemeasurable
    _ = _ := by simp only [h2, lintegral_const]; rw [mul_comm]

end PlaneSections
end

module

public import Mathlib
public import PlaneSections.Slice

@[expose] public section

/-!
# Plane sections of sets in Euclidean three-space and orthonormal frames
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal RealInnerProductSpace

namespace PlaneSections

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The area of the section of `K` by the plane `{x | ⟪n, x⟫ = r}` for a unit vector `n`,
measured by the Euclidean area of the parallel plane through the origin. -/
noncomputable def sectionArea (K : Set E3) (n : E3) (r : ℝ) : ℝ :=
  volume.real {y : (ℝ ∙ n)ᗮ | (y : E3) + r • n ∈ K}

/-- Coordinates in an orthonormal basis, with the first coordinate separated. -/
noncomputable def frame (b : OrthonormalBasis (Fin 3) ℝ E3) : (ℝ × (ℝ × ℝ)) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.1 • b 0 + p.2.1 • b 1 + p.2.2 • b 2
      map_add' := by intro p q; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
      invFun := fun x => (⟪b 0, x⟫, (⟪b 1, x⟫, ⟪b 2, x⟫))
      left_inv := by
        intro p
        have h := b.orthonormal
        have h' := fun i j => orthonormal_iff_ite.1 h i j
        ext <;> simp [inner_add_right, inner_smul_right, h']
      right_inv := by
        intro x
        have := b.sum_repr x
        simp only [Fin.sum_univ_three, b.repr_apply_apply] at this
        exact this }

theorem frame_apply (b : OrthonormalBasis (Fin 3) ℝ E3) (p : ℝ × (ℝ × ℝ)) :
    frame b p = p.1 • b 0 + p.2.1 • b 1 + p.2.2 • b 2 := rfl

theorem inner_frame (b : OrthonormalBasis (Fin 3) ℝ E3) (p : ℝ × (ℝ × ℝ)) :
    ⟪b 0, frame b p⟫ = p.1 := by
  have h' := fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  simp [frame_apply, inner_add_right, inner_smul_right, h']

theorem mp_three : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => (![p.1, p.2.1, p.2.2] : Fin 3 → ℝ)) := by
  have h1 := (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (Prod.map id (MeasurableEquiv.finTwoArrow (α := ℝ)).symm)
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod h1
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  convert h3.comp h2 using 1
  ext p i
  fin_cases i <;> rfl

theorem frame_mp (b : OrthonormalBasis (Fin 3) ℝ E3) : MeasurePreserving (frame b) := by
  have h := b.measurePreserving_repr_symm.comp ((PiLp.volume_preserving_toLp (Fin 3)).comp mp_three)
  convert h using 1
  ext1 p
  have := b.sum_repr_symm (WithLp.toLp 2 ![p.1, p.2.1, p.2.2])
  simp only [Fin.sum_univ_three] at this
  simpa [frame_apply] using this

theorem frame_volume (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set E3) :
    volume (frame b ⁻¹' K) = volume K :=
  (frame_mp b).measure_preimage_equiv (f := (frame b).toHomeomorph.toMeasurableEquiv) K

theorem frame_real (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set E3) :
    volume.real (frame b ⁻¹' K) = volume.real K := by simp only [Measure.real, frame_volume]

theorem exists_basis {n : E3} (hn : ‖n‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = n := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => n)) := by
    constructor
    · intro i; exact hn
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

/-- The section area in an adapted frame. -/
theorem sectionArea_frame (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set E3) (r : ℝ) :
    sectionArea K (b 0) r = area (frame b ⁻¹' K) r := by
  have h' := fun i j => orthonormal_iff_ite.1 b.orthonormal i j
  have hm : ∀ j : Fin 3, j ≠ 0 → b j ∈ (ℝ ∙ b 0)ᗮ := by
    intro j hj
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, h', ite_eq_right hj.symm]
  have hfr : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hd : finrank ℝ (ℝ ∙ b 0)ᗮ = 2 := by
    refine Submodule.finrank_orthogonal_span_singleton ?_
    intro h; have := h' 0 0; simp [h] at this
  let v : Fin 2 → (ℝ ∙ b 0)ᗮ := ![⟨b 1, hm 1 (by decide)⟩, ⟨b 2, hm 2 (by decide)⟩]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, h', Submodule.coe_inner]
  let B : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ b 0)ᗮ := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge
  have hB : MeasurePreserving (fun p : ℝ × ℝ => B.repr.symm (WithLp.toLp 2 ![p.1, p.2])) := by
    have h1 := (volume_preserving_finTwoArrow ℝ).symm
    have := B.measurePreserving_repr_symm.comp ((PiLp.volume_preserving_toLp (Fin 2)).comp h1)
    exact this
  let T : ℝ × ℝ ≃ᵐ (ℝ ∙ b 0)ᗮ := ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))).trans B.repr.symm.toHomeomorph.toMeasurableEquiv
  have hT : MeasurePreserving T := hB
  have hval : ∀ p : ℝ × ℝ, ((T p : (ℝ ∙ b 0)ᗮ) : E3) = p.1 • b 1 + p.2 • b 2 := by
    intro p
    have := B.sum_repr_symm (WithLp.toLp 2 ![p.1, p.2])
    simp only [Fin.sum_univ_two] at this
    have h2 : T p = p.1 • B 0 + p.2 • B 1 := by
      change B.repr.symm (WithLp.toLp 2 ![p.1, p.2]) = _
      rw [← this]; simp
    rw [h2]
    simp [B, v]
  rw [sectionArea, area, Measure.real, Measure.real,
    ← hT.measure_preimage_equiv {y : (ℝ ∙ b 0)ᗮ | (y : E3) + r • b 0 ∈ K}]
  congr 2
  ext p
  simp only [mem_preimage, mem_ofPred_eq, hval, slice, frame_apply]
  rw [show p.1 • b 1 + p.2 • b 2 + r • b 0 = r • b 0 + p.1 • b 1 + p.2 • b 2 by abel]

/-- The section area as a volume, which makes its measurability in the direction visible. -/
theorem sectionArea_eq_volume {K : Set E3} {n : E3} (hn : ‖n‖ = 1) (r : ℝ) :
    sectionArea K n r
      = volume.real {x : E3 | ⟪n, x⟫ ∈ Icc (0:ℝ) 1 ∧ x + (r - ⟪n, x⟫) • n ∈ K} := by
  obtain ⟨b, rfl⟩ := exists_basis hn
  rw [sectionArea_frame, ← frame_real b]
  have : frame b ⁻¹' {x : E3 | ⟪b 0, x⟫ ∈ Icc (0:ℝ) 1 ∧ x + (r - ⟪b 0, x⟫) • b 0 ∈ K}
      = Icc (0:ℝ) 1 ×ˢ slice (frame b ⁻¹' K) r := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq, inner_frame, mem_prod, slice]
    have : frame b p + (r - p.1) • b 0 = frame b (r, p.2) := by
      simp only [frame_apply, sub_smul]; abel
    rw [this]
  rw [this, Measure.real, Measure.volume_eq_prod, Measure.prod_prod]
  simp [area, Measure.real]

theorem measurable_sectionArea {K : Set E3} (hK : MeasurableSet K) :
    Measurable (fun p : sphere (0 : E3) 1 × ℝ => sectionArea K p.1 p.2) := by
  have h1 : (fun p : sphere (0 : E3) 1 × ℝ => sectionArea K p.1 p.2) = fun p =>
      (volume (Prod.mk p ⁻¹' {z : (sphere (0 : E3) 1 × ℝ) × E3 | ⟪(z.1.1 : E3), z.2⟫ ∈ Icc (0:ℝ) 1 ∧
        z.2 + (z.1.2 - ⟪(z.1.1 : E3), z.2⟫) • (z.1.1 : E3) ∈ K})).toReal := by
    ext p
    rw [sectionArea_eq_volume (by simp)]; rfl
  rw [h1]
  refine (measurable_measure_prodMk_left ?_).ennreal_toReal
  have hi : Continuous fun z : (sphere (0 : E3) 1 × ℝ) × E3 => ⟪(z.1.1 : E3), z.2⟫ := by fun_prop
  have hs : Continuous fun z : (sphere (0 : E3) 1 × ℝ) × E3 =>
      z.2 + (z.1.2 - ⟪(z.1.1 : E3), z.2⟫) • (z.1.1 : E3) := by fun_prop
  exact (hi.measurable measurableSet_Icc).inter (hs.measurable hK)

theorem sectionArea_nonneg (K : Set E3) (n : E3) (r : ℝ) : 0 ≤ sectionArea K n r :=
  measureReal_nonneg

end PlaneSections
end

module

public import Mathlib
public import PlaneSections.Vendor.BrunnMinkowski

@[expose] public section

/-!
# The Brunn-Minkowski inequality for compact sets and any Haar measure
-/

open MeasureTheory Set Module
open scoped Pointwise ENNReal

namespace PlaneSections

/-- The Minkowski combination `(1-t)A + tB`. -/
def mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : ℝ) (A B : Set V) : Set V :=
  (1 - t) • A + t • B

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

theorem bm_ennreal {d : ℕ} (hd : finrank ℝ V = d + 1) {A B : Set V}
    (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) :
    μ A ^ ((d:ℝ)+1)⁻¹ + μ B ^ ((d:ℝ)+1)⁻¹ ≤ μ (A + B) ^ ((d:ℝ)+1)⁻¹ := by
  let e : V ≃L[ℝ] (Fin (d+1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hd])
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  obtain ⟨c, hc0, hct, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ.map e = c • volume := by
    refine ⟨_, ?_, ?_, Measure.isAddLeftInvariant_eq_smul (μ.map e) volume⟩
    · have := Measure.isAddLeftInvariant_eq_smul (μ.map e) volume
      intro h
      have h1 := ENNReal.coe_eq_zero.1 h
      have h0 : μ.map e = 0 := by rw [this, h1, zero_smul]
      exact (NeZero.ne (μ.map e)) h0
    · exact ENNReal.coe_ne_top
  have key : ∀ S : Set V, μ S = c * volume (e '' S) := by
    intro S
    have h1 : μ.map e (e '' S) = μ S := by
      have h2 := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) (e '' S)
      change μ.map e (e '' S) = μ (e ⁻¹' (e '' S)) at h2
      rw [h2, preimage_image_eq S e.injective]
    rw [← h1, hc]; simp
  have hbm := GMTFoundations.Vendor.Isoperimetric.brunn_minkowski (hA'.image e)
    (hA.image e.continuous).measurableSet (hB'.image e) (hB.image e.continuous).measurableSet
    ((hA.image e.continuous).add (hB.image e.continuous)).measurableSet
  have hs : e '' A + e '' B = e '' (A + B) := (image_add e).symm
  have hp : (0:ℝ) ≤ ((d:ℝ)+1)⁻¹ := by positivity
  rw [key A, key B, key (A+B), ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp,
    ENNReal.mul_rpow_of_nonneg _ _ hp, ← mul_add, ← hs]
  gcongr

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isCompact_mix {t : ℝ} {A B : Set V} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (mix t A B) := (hA.smul _).add (hB.smul _)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mem_mix {t : ℝ} {A B : Set V} {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    (1 - t) • x + t • y ∈ mix t A B := add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mem_mix_iff {t : ℝ} {A B : Set V} {z : V} :
    z ∈ mix t A B ↔ ∃ x ∈ A, ∃ y ∈ B, (1 - t) • x + t • y = z := by
  simp only [mix, Set.mem_add, mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩

/-- Brunn-Minkowski for `(1-t)A + tB`, real valued. -/
theorem bm_real {d : ℕ} (hd : finrank ℝ V = d + 1) {A B : Set V}
    (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((1 - t) * μ.real A ^ ((d:ℝ)+1)⁻¹ + t * μ.real B ^ ((d:ℝ)+1)⁻¹) ^ (d+1)
      ≤ μ.real (mix t A B) := by
  have hp : (0:ℝ) ≤ ((d:ℝ)+1)⁻¹ := by positivity
  have hd0 : ((d:ℝ)+1) ≠ 0 := by positivity
  have h := bm_ennreal μ hd (hA.smul (1-t)) (hB.smul t) hA'.smul_set hB'.smul_set
  have hf : ∀ S : Set V, IsCompact S → ∀ s : ℝ, 0 ≤ s →
      (μ (s • S) ^ ((d:ℝ)+1)⁻¹).toReal = s * μ.real S ^ ((d:ℝ)+1)⁻¹ := by
    intro S hS s hs
    rw [Measure.addHaar_smul, hd, abs_of_nonneg (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    push_cast
    rw [mul_inv_cancel₀ hd0, Real.rpow_one]
  have hfin : ∀ S : Set V, IsCompact S → μ S ^ ((d:ℝ)+1)⁻¹ ≠ ∞ := fun S hS =>
    ENNReal.rpow_ne_top_of_nonneg hp hS.measure_lt_top.ne
  have h2 := ENNReal.toReal_mono (hfin _ (isCompact_mix hA hB)) h
  rw [ENNReal.toReal_add (hfin _ (hA.smul _)) (hfin _ (hB.smul _)), hf A hA _ (by linarith),
    hf B hB _ h0, ← ENNReal.toReal_rpow] at h2
  have h1' : 0 ≤ 1 - t := by linarith
  calc _ ≤ ((μ (mix t A B)).toReal ^ ((d:ℝ)+1)⁻¹) ^ (d+1) := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      push_cast
      rw [inv_mul_cancel₀ hd0, Real.rpow_one]; rfl

/-- The form of Brunn-Minkowski that does not see the dimension. -/
theorem bm_min {A B : Set V} (hn : 0 < finrank ℝ V)
    (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {z : ℝ} (hz : 0 ≤ z) (ha : z < μ.real A) (hb : z < μ.real B) :
    z < μ.real (mix t A B) := by
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ V = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have hd0 : ((d:ℝ)+1) ≠ 0 := by positivity
  have hp : (0:ℝ) < ((d:ℝ)+1)⁻¹ := by positivity
  set m := min (μ.real A) (μ.real B)
  have hzm : z < m := lt_min ha hb
  have hm : 0 ≤ m := hz.trans hzm.le
  refine hzm.trans_le (le_trans ?_ (bm_real μ hd hA hB hA' hB' h0 h1))
  have e : m = ((1-t) * m ^ ((d:ℝ)+1)⁻¹ + t * m ^ ((d:ℝ)+1)⁻¹) ^ (d+1) := by
    rw [← add_mul, sub_add_cancel, one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hm]
    push_cast
    rw [inv_mul_cancel₀ hd0, Real.rpow_one]
  have h1' : 0 ≤ 1 - t := by linarith
  conv_lhs => rw [e]
  gcongr
  · exact min_le_left _ _
  · exact min_le_right _ _

end PlaneSections
end

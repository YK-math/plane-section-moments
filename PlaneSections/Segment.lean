module

public import Mathlib
public import PlaneSections.Chord

@[expose] public section

/-!
# Concavity along the segment and the equality cases
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal

namespace PlaneSections

theorem mix_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : Set V}
    (hL : L.Nonempty) : mix 0 K L = K := by
  obtain ⟨y, hy⟩ := hL
  ext z; rw [mem_mix_iff]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; simpa using hx
  · intro hz; exact ⟨z, hz, y, hy, by simp⟩

theorem mix_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : Set V}
    (hK : K.Nonempty) : mix 1 K L = L := by
  obtain ⟨y, hy⟩ := hK
  ext z; rw [mem_mix_iff]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; simpa using hy
  · intro hz; exact ⟨y, hy, z, hz, by simp⟩

/-- Nearby members of the segment are contained in slight enlargements of each other. -/
theorem mix_subset {K L : Set E3} (hK : Body K) (hL : Body L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      ∃ c : E3, mix s K L ⊆ c +ᵥ (1 + C * |s - t|) • mix t K L := by
  obtain ⟨x0, hx0⟩ := hK.int
  obtain ⟨y0, hy0⟩ := hL.int
  obtain ⟨ρ1, hρ1, hb1⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx0)
  obtain ⟨ρ2, hρ2, hb2⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hy0)
  obtain ⟨R1, hR1⟩ := hK.compact.isBounded.exists_norm_le
  obtain ⟨R2, hR2⟩ := hL.compact.isBounded.exists_norm_le
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  have hR10 : 0 ≤ R1 := (norm_nonneg x0).trans (hR1 x0 (interior_subset hx0))
  have hR20 : 0 ≤ R2 := (norm_nonneg y0).trans (hR2 y0 (interior_subset hy0))
  set R := R1 + R2 + 1
  have hR : 0 < R := by positivity
  refine ⟨2 * R / ρ, by positivity, fun s hs t ht => ?_⟩
  set δ := 2 * R / ρ * |s - t| with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set z : E3 := (1 - t) • x0 + t • y0 with hz
  refine ⟨-(δ • z), ?_⟩
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mix_iff.1 hp
  rcases eq_or_ne s t with rfl | hst
  · have : δ = 0 := by simp [hδ]
    rw [mem_vadd_set]
    exact ⟨_, ⟨_, hp, rfl⟩, by simp [this]⟩
  have hδp : 0 < δ := by
    have : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
    positivity
  -- the displacement divided by δ is short
  set w : E3 := (δ⁻¹ * (s - t)) • (y - x) with hw
  have hwn : ‖w‖ < ρ := by
    rw [hw, norm_smul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδp]
    have h1 : ‖y - x‖ < R := by
      have := norm_sub_le y x
      have := hR1 x hx
      have := hR2 y hy
      simp only [R]; linarith
    have h2 : δ⁻¹ * |s - t| = ρ / (2 * R) := by
      have : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
      rw [hδ]; field_simp
    rw [h2]
    calc _ ≤ ρ / (2 * R) * R := by gcongr
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  have hzw : z + w ∈ mix t K L := by
    have e : z + w = (1 - t) • (x0 + w) + t • (y0 + w) := by rw [hz]; module
    rw [e]
    refine mem_mix (hb1 ?_) (hb2 ?_)
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hwn.trans_le (min_le_left _ _)
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hwn.trans_le (min_le_right _ _)
  have hpt : (1 - t) • x + t • y ∈ mix t K L := mem_mix hx hy
  have hcv : Convex ℝ (mix t K L) := (hK.mix hL ht.1 ht.2).convex
  rw [mem_vadd_set]
  refine ⟨((1 - t) • x + t • y) + δ • (z + w), ?_, ?_⟩
  · rw [hcv.add_smul zero_le_one hδ0, one_smul]
    exact add_mem_add hpt (smul_mem_smul_set hzw)
  · have e2 : δ • w = (s - t) • (y - x) := by
      rw [hw, smul_smul, ← mul_assoc, mul_inv_cancel₀ hδp.ne', one_mul]
    have e3 : δ • (z + w) = δ • z + (s - t) • (y - x) := (smul_add δ z w).trans (by rw [e2])
    rw [vadd_eq_add, e3]
    clear_value z
    module

variable {J : Set E3 → ℝ} {h : ℝ}

theorem Admissible.continuousOn (A : Admissible J h) {K L : Set E3} (hK : Body K) (hL : Body L) :
    ContinuousOn (fun s => J (mix s K L) ^ h⁻¹) (Icc 0 1) := by
  have hh : 0 < h := zero_lt_one.trans_le A.one_le
  obtain ⟨C, hC, hsub⟩ := mix_subset hK hL
  set Y := fun s => J (mix s K L) ^ h⁻¹ with hY
  have step : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, Y s ≤ (1 + C * |s - t|) * Y t := by
    intro s hs t ht
    obtain ⟨c, hc⟩ := hsub s hs t ht
    have bs := hK.mix hL hs.1 hs.2
    have bt := hK.mix hL ht.1 ht.2
    have hp : 0 < 1 + C * |s - t| := by positivity
    have h1 := A.mono bs ((bt.smul hp).vadd c) hc
    rw [A.vadd c (bt.smul hp), A.smul bt hp] at h1
    have h2 := Real.rpow_le_rpow (A.pos bs).le h1 (inv_nonneg.2 hh.le)
    rwa [Real.mul_rpow (by positivity) (A.pos bt).le, ← Real.rpow_mul hp.le,
      mul_inv_cancel₀ hh.ne', Real.rpow_one] at h2
  have hpos : ∀ s ∈ Icc (0:ℝ) 1, 0 < Y s := fun s hs =>
    Real.rpow_pos_of_pos (A.pos (hK.mix hL hs.1 hs.2)) _
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  set B := (1 + C) * Y 0
  have hB : ∀ s ∈ Icc (0:ℝ) 1, Y s ≤ B := by
    intro s hs
    refine (step s hs 0 h0).trans ?_
    have := (hpos 0 h0).le
    have h3 : |s - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2
    have : C * |s - 0| ≤ C * 1 := by gcongr
    simp only [B]; gcongr; linarith
  have hB0 : 0 ≤ B := (hpos 0 h0).le.trans (hB 0 h0)
  have hlip : LipschitzOnWith (Real.toNNReal (C * B)) Y (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    have key : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, Y s - Y t ≤ C * B * |s - t| := by
      intro s hs t ht
      have h4 := step s hs t ht
      have h5 : C * |s - t| * Y t ≤ C * |s - t| * B := by gcongr; exact hB t ht
      linarith
    exact ⟨key s hs t ht, by rw [abs_sub_comm]; exact key t ht s hs⟩
  exact hlip.continuousOn

/-- Homothetic bodies. -/
def Homothetic (K L : Set E3) : Prop := ∃ a : ℝ, 0 < a ∧ ∃ c : E3, L = c +ᵥ a • K

/-- **The concavity principle.** An admissible functional satisfies the Brunn-Minkowski
inequality of its degree, with equality only for homothetic bodies. -/
theorem Admissible.concave (A : Admissible J h) {K L : Set E3} (hK : Body K) (hL : Body L)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (1 - t) * J K ^ h⁻¹ + t * J L ^ h⁻¹ ≤ J (mix t K L) ^ h⁻¹ ∧
      ((1 - t) * J K ^ h⁻¹ + t * J L ^ h⁻¹ = J (mix t K L) ^ h⁻¹ ↔ Homothetic K L) := by
  have hh : 0 < h := zero_lt_one.trans_le A.one_le
  have hc := A.continuousOn hK hL
  set Y := fun s => J (mix s K L) ^ h⁻¹ with hY
  have Y0 : Y 0 = J K ^ h⁻¹ := by simp only [hY, mix_zero hL.nonempty]
  have Y1 : Y 1 = J L ^ h⁻¹ := by simp only [hY, mix_one hK.nonempty]
  have H : ∀ s r, 0 ≤ s → s < r → r ≤ 1 →
      ∃ τ ∈ Ioo s r, (r - τ) * Y s + (τ - s) * Y r ≤ (r - s) * Y τ := by
    intro s r hs hsr hr
    obtain ⟨τ, hτ, hle, -⟩ := A.chord hK hL hs hsr hr
    exact ⟨τ, hτ, hle⟩
  rw [← Y0, ← Y1]
  change _ ≤ Y t ∧ (_ = Y t ↔ _)
  have main := concave_of_chords hc H le_rfl h0 h1 le_rfl
  refine ⟨by linarith, ⟨fun heq => ?_, ?_⟩⟩
  · by_contra hnot
    obtain ⟨τ, hτ, -, hlt⟩ := A.chord hK hL le_rfl zero_lt_one le_rfl
    have hlt := hlt (by rw [mix_zero hL.nonempty, mix_one hK.nonempty]; exact hnot)
    change (1 - τ) * Y 0 + (τ - 0) * Y 1 < (1 - 0) * Y τ at hlt
    rcases lt_trichotomy t τ with h | h | h
    · have h2 := concave_of_chords hc H le_rfl h0 h hτ.2.le
      have : t * ((1 - τ) * Y 0 + (τ - 0) * Y 1) < t * ((1 - 0) * Y τ) := by gcongr
      have h3 : τ * ((1 - t) * Y 0 + t * Y 1) < τ * Y t := by linarith
      rw [heq] at h3; exact lt_irrefl _ h3
    · subst h; linarith
    · have h2 := concave_of_chords hc H hτ.1.le h h1 le_rfl
      have h1' : 0 < 1 - t := by linarith
      have : (1 - t) * ((1 - τ) * Y 0 + (τ - 0) * Y 1) < (1 - t) * ((1 - 0) * Y τ) := by gcongr
      have h3 : (1 - τ) * ((1 - t) * Y 0 + t * Y 1) < (1 - τ) * Y t := by linarith
      rw [heq] at h3; exact lt_irrefl _ h3
  · rintro ⟨a, ha, c, rfl⟩
    have e : mix t K (c +ᵥ a • K) = (t • c) +ᵥ ((1 - t) + t * a) • K := by
      rw [hK.convex.add_smul (by linarith) (by positivity), mix, ← smul_vadd_set', smul_smul,
        ← singleton_vadd, ← singleton_vadd, vadd_eq_add, vadd_eq_add]
      abel
    have hp : 0 < (1 - t) + t * a := by have := sub_pos.2 h1; positivity
    rw [Y0, Y1]
    simp only [hY]
    rw [e, A.vadd _ (hK.smul hp), A.vadd _ (hK.smul ha), A.smul hK hp, A.smul hK ha,
      Real.mul_rpow (by positivity) (A.pos hK).le, Real.mul_rpow (by positivity) (A.pos hK).le,
      ← Real.rpow_mul hp.le, ← Real.rpow_mul ha.le, mul_inv_cancel₀ hh.ne', Real.rpow_one,
      Real.rpow_one]
    ring

end PlaneSections
end

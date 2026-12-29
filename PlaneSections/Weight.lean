module

public import Mathlib

@[expose] public section

/-!
# The numerical inequality and the sign change argument for the thin boxes
-/

open MeasureTheory Set
open scoped ENNReal

namespace PlaneSections

/-- The elementary inequality behind the failure of concavity for exponents `q = 4 + 2 a ≥ 8`. -/
theorem weight_ineq {a : ℝ} (ha : 2 ≤ a) : ∃ e : ℝ, 0 ≤ e ∧ 56 * e < 16 * (a / 50) ∧
    ∀ s : ℝ, s ^ 2 = 1 / 100 → ∀ t : ℝ, |t| ≤ 1 →
      2 * (1 + t ^ 2) ^ a + 2 * (99/100) ^ 3 * (a / 50 * (1 - t ^ 2) ^ 2)
        ≤ (99/100) ^ 3 * (((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ a
            + (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ a)
          + 2 * (99/100) ^ 3 * (e * (1 + t ^ 2) ^ 2) := by
  set P : ℝ := 2 ^ (a - 2) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow (by norm_num) (by linarith)
  refine ⟨max (3062/100000 - a / 100) 0 * P, by positivity, ?_, ?_⟩
  · rcases le_or_gt (3062/100000 - a / 100) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h.le]
      have h1 : P ≤ 1 + (a - 2) / 2 * 3 := by
        have := rpow_one_add_le_one_add_mul_self (s := 3) (p := (a - 2) / 2) (by norm_num)
          (by linarith) (by linarith)
        have e : P = (1 + 3) ^ ((a - 2) / 2) := by
          rw [hP, show (1:ℝ) + 3 = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [e]; exact this
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      nlinarith [sq_nonneg (a - 2)]
  · intro s hs t ht
    have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
    set m : ℝ := 1 + t ^ 2 with hm
    have m1 : 1 ≤ m := by rw [hm]; nlinarith [sq_nonneg t]
    have m0 : 0 < m := by linarith
    have hma : m ^ a = m ^ (a - 2) * m ^ 2 := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_add m0]; norm_num
    set X := m ^ (a - 2) with hX
    have X1 : 1 ≤ X := Real.one_le_rpow m1 (by linarith)
    have XP : X ≤ P := Real.rpow_le_rpow m0.le (by linarith) (by linarith)
    -- Bernoulli's inequality
    have ber : ∀ Y : ℝ, 0 ≤ Y → X * (m ^ 2 + a / 2 * (Y ^ 2 - m ^ 2)) ≤ Y ^ a := by
      intro Y hY
      have h1 : 1 + a / 2 * ((Y / m) ^ 2 - 1) ≤ Y ^ a / m ^ a := by
        have := one_add_mul_self_le_rpow_one_add (s := (Y / m) ^ 2 - 1) (p := a / 2)
          (by nlinarith [sq_nonneg (Y / m)]) (by linarith)
        rw [add_sub_cancel] at this
        refine this.trans_eq ?_
        rw [← Real.div_rpow hY m0.le, ← Real.rpow_natCast (Y / m) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [le_div_iff₀ (Real.rpow_pos_of_pos m0 _), hma] at h1
      refine le_trans (le_of_eq ?_) h1
      field_simp
    have b1 := ber ((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) (by positivity)
    have b2 := ber (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) (by positivity)
    have sum : ((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ 2 + (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ 2
        = 2 * (1 + 1/100) ^ 2 * m ^ 2 + 8 / 100 * (1 - t ^ 2) ^ 2 := by
      have e : ((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ 2 + (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ 2
        = 2 * (1 + s ^ 2) ^ 2 * m ^ 2 + 8 * s ^ 2 * (1 - t ^ 2) ^ 2 := by rw [hm]; ring
      rw [e, hs]; ring
    have low : X * (2 * m ^ 2 + a / 50 * m ^ 2 + a / 25 * (1 - t ^ 2) ^ 2)
        ≤ ((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ a + (t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ a := by
      refine le_trans ?_ (add_le_add b1 b2)
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have : m ^ 2 + a / 2 * (((1 - s) ^ 2 + t ^ 2 * (1 + s) ^ 2) ^ 2 - m ^ 2)
          + (m ^ 2 + a / 2 * ((t ^ 2 * (1 - s) ^ 2 + (1 + s) ^ 2) ^ 2 - m ^ 2))
          = 2 * m ^ 2 + a / 2 * (2 * (1 + 1/100) ^ 2 * m ^ 2 + 8 / 100 * (1 - t ^ 2) ^ 2 - 2 * m ^ 2) := by
        rw [← sum]; ring
      rw [this]
      have : 0 ≤ a * m ^ 2 := by positivity
      nlinarith
    have main := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ (99/100) ^ 3)
    have e0 : (3062/100000 - a / 100) * X ≤ max (3062/100000 - a / 100) 0 * P :=
      mul_le_mul (le_max_left _ _) XP (by linarith) (le_max_right _ _)
    have e1 := mul_le_mul_of_nonneg_right e0 (sq_nonneg m)
    have e2 : a / 50 * (1 - t ^ 2) ^ 2 ≤ X * (a / 50 * (1 - t ^ 2) ^ 2) :=
      le_mul_of_one_le_left (by positivity) X1
    have e3 : 0 ≤ X * m ^ 2 := by positivity
    rw [hma]
    nlinarith

theorem lt_of_add_le_add {x m b n : ℝ≥0∞} (h : b + n ≤ x + m) (hmn : m < n) (hb : b ≠ ∞) :
    b < x := by
  by_contra hx
  have h1 : x + m ≤ b + m := add_le_add_left (not_lt.1 hx) m
  have h2 : b + m < b + n := ENNReal.add_lt_add_left hb hmn
  exact absurd (h.trans h1) (not_le.2 h2)

theorem integral_quartic (c d : ℝ) :
    ∫ t in (-1:ℝ)..1, (c * (1 + t ^ 2) ^ 2 + d * (1 - t ^ 2) ^ 2) = c * (56/15) + d * (16/15) := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (t + 2/3 * t ^ 3 + t ^ 5 / 5)
      + d * (t - 2/3 * t ^ 3 + t ^ 5 / 5)) (c * (1 + t ^ 2) ^ 2 + d * (1 - t ^ 2) ^ 2) t := by
    intro t
    have h1 := hasDerivAt_id t
    have h3 := hasDerivAt_pow 3 t
    have h5 := hasDerivAt_pow 5 t
    refine ((((h1.add (h3.const_mul (2/3))).add (h5.div_const 5)).const_mul c).add
      (((h1.sub (h3.const_mul (2/3))).add (h5.div_const 5)).const_mul d)).congr_deriv ?_
    norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t : ℝ => c * (1 + t ^ 2) ^ 2 + d * (1 - t ^ 2) ^ 2).intervalIntegrable _ _)]
  ring

theorem lintegral_quartic {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∫⁻ t in Icc (-1:ℝ) 1, ENNReal.ofReal (c * (1 + t ^ 2) ^ 2 + d * (1 - t ^ 2) ^ 2)
      = ENNReal.ofReal (c * (56/15) + d * (16/15)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), integral_quartic]
  · exact (by fun_prop : Continuous fun t : ℝ => c * (1 + t ^ 2) ^ 2 + d * (1 - t ^ 2) ^ 2).integrableOn_Icc
  · exact Filter.Eventually.of_forall fun t => by positivity

/-- Integration against a weight that is nonincreasing in `|t|`. -/
theorem weighted_lt {G : ℝ → ℝ≥0∞} (hG : Measurable G) (ha : ∀ s t, |s| ≤ |t| → G t ≤ G s)
    (hp : ∀ t, 0 < G t) {A B : ℝ → ℝ} (hA : Measurable A) (hB : Measurable B) (hB1 : ∀ t, 1 ≤ B t)
    (hA0 : ∀ t, 0 ≤ A t) (hfin : ∫⁻ t in Icc (-1:ℝ) 1, G t * ENNReal.ofReal (B t) ≠ ∞)
    {k b e : ℝ} (hk : 0 < k) (hb : 0 < b) (he : 0 ≤ e) (heb : 56 * e < 16 * b)
    (h : ∀ t : ℝ, |t| ≤ 1 → B t + k * (b * (1 - t ^ 2) ^ 2) ≤ A t + k * (e * (1 + t ^ 2) ^ 2)) :
    ∫⁻ t in Icc (-1:ℝ) 1, G t * ENNReal.ofReal (B t)
      < ∫⁻ t in Icc (-1:ℝ) 1, G t * ENNReal.ofReal (A t) := by
  set N : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (0 * (1 + t ^ 2) ^ 2 + (k * b) * (1 - t ^ 2) ^ 2) with hN
  set M : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal ((k * e) * (1 + t ^ 2) ^ 2 + 0 * (1 - t ^ 2) ^ 2) with hM
  have mN : Measurable N := by fun_prop
  have mM : Measurable M := by fun_prop
  have iN : ∫⁻ t in Icc (-1:ℝ) 1, N t = ENNReal.ofReal (0 * (56/15) + (k * b) * (16/15)) :=
    lintegral_quartic le_rfl (by positivity)
  have iM : ∫⁻ t in Icc (-1:ℝ) 1, M t = ENNReal.ofReal ((k * e) * (56/15) + 0 * (16/15)) :=
    lintegral_quartic (by positivity) le_rfl
  have iMN : ∫⁻ t in Icc (-1:ℝ) 1, M t < ∫⁻ t in Icc (-1:ℝ) 1, N t := by
    rw [iN, iM]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    nlinarith
  -- the sign change
  set r := Real.sqrt (e / b) with hr
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have r2 : r ^ 2 * b = e := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have r1 : r < 1 := by
    rw [hr, Real.sqrt_lt' one_pos, div_lt_iff₀ hb]; linarith
  set t0 := Real.sqrt ((1 - r) / (1 + r)) with ht0
  have t02 : t0 ^ 2 * (1 + r) = 1 - r := by
    rw [ht0, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]; field_simp
  have t0p : 0 < t0 := Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
  have t01 : t0 ≤ 1 := by
    rw [ht0]; refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [one_pow, div_le_one (by linarith)]; linarith
  have fac : ∀ t : ℝ, b * (1 - t ^ 2) ^ 2 - e * (1 + t ^ 2) ^ 2
      = b * ((1 + r) * (t0 ^ 2 - t ^ 2)) * ((1 - t ^ 2) + r * (1 + t ^ 2)) := by
    intro t; rw [← r2, mul_sub, mul_comm (1 + r) (t0 ^ 2), t02]; ring
  have sg : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ (1 - t ^ 2) + r * (1 + t ^ 2) := by
    intro t ht
    have : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht
    have := mul_nonneg r0 (by positivity : (0:ℝ) ≤ 1 + t ^ 2)
    linarith
  -- finiteness of `G t0`
  have hG0 : G t0 ≠ ∞ := by
    intro hinf
    apply hfin
    have h1 : ∫⁻ t in Icc (-t0) t0, (∞ : ℝ≥0∞) ≤ ∫⁻ t in Icc (-1:ℝ) 1, G t * ENNReal.ofReal (B t) := by
      refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans
        (lintegral_mono_set (Icc_subset_Icc (by linarith) t01))
      have : G t = ∞ := top_le_iff.1 (hinf ▸ ha t t0 (by
        rw [abs_of_pos t0p]; exact abs_le.2 ht))
      rw [this, ENNReal.top_mul]
      exact (ENNReal.ofReal_pos.2 (by linarith [hB1 t])).ne'
    rw [setLIntegral_const, Real.volume_Icc, ENNReal.top_mul] at h1
    · exact top_le_iff.1 h1
    · exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  -- comparison of the two quartics against `G`
  have fM : ∫⁻ t in Icc (-1:ℝ) 1, G t * M t ≠ ∞ := by
    have h1 : ∫⁻ t in Icc (-1:ℝ) 1, G t * M t
        ≤ ENNReal.ofReal (k * e * 4) * ∫⁻ t in Icc (-1:ℝ) 1, G t * ENNReal.ofReal (B t) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ht)
      calc G t * M t ≤ G t * (ENNReal.ofReal (k * e * 4) * ENNReal.ofReal (B t)) := by
            refine mul_le_mul_right ?_ _
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : (1 + t ^ 2) ^ 2 ≤ 4 * B t := by nlinarith [hB1 t, sq_nonneg t]
            have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ k * e)
            linarith
        _ = _ := by ring
    exact (h1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)).ne
  have cmp : ∫⁻ t in Icc (-1:ℝ) 1, G t * M t < ∫⁻ t in Icc (-1:ℝ) 1, G t * N t := by
    refine lt_of_add_le_add (m := G t0 * ∫⁻ t in Icc (-1:ℝ) 1, M t)
      (n := G t0 * ∫⁻ t in Icc (-1:ℝ) 1, N t) ?_ ?_ fM
    · rw [← lintegral_const_mul _ mM, ← lintegral_const_mul _ mN,
        ← lintegral_add_left (f := fun t => G t * M t) (hG.mul mM),
        ← lintegral_add_left (f := fun t => G t * N t) (hG.mul mN)]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have ht1 : |t| ≤ 1 := abs_le.2 ht
      have f := fac t
      have s1 := sg t ht1
      rcases le_total |t| t0 with hc | hc
      · have hGG : G t0 ≤ G t := ha t t0 (by rwa [abs_of_pos t0p])
        have hMN : M t ≤ N t := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : t ^ 2 ≤ t0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
          have : 0 ≤ b * ((1 + r) * (t0 ^ 2 - t ^ 2)) * ((1 - t ^ 2) + r * (1 + t ^ 2)) :=
            mul_nonneg (mul_nonneg hb.le (mul_nonneg (by linarith) (by linarith))) s1
          rw [← f] at this
          have := mul_nonneg hk.le this
          linarith
        obtain ⟨d, hd⟩ := exists_add_of_le hGG
        rw [hd]
        calc (G t0 + d) * M t + G t0 * N t = G t0 * (M t + N t) + d * M t := by ring
          _ ≤ G t0 * (M t + N t) + d * N t := by gcongr
          _ = _ := by ring
      · have hGG : G t ≤ G t0 := ha t0 t (by rwa [abs_of_pos t0p])
        have hMN : N t ≤ M t := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : t0 ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ t0p.le hc 2
          have : 0 ≤ b * ((1 + r) * (t ^ 2 - t0 ^ 2)) * ((1 - t ^ 2) + r * (1 + t ^ 2)) :=
            mul_nonneg (mul_nonneg hb.le (mul_nonneg (by linarith) (by linarith))) s1
          have := mul_nonneg hk.le this
          have f' := congrArg (fun z => k * z) f
          linarith
        obtain ⟨d, hd⟩ := exists_add_of_le hGG
        rw [hd]
        calc G t * M t + (G t + d) * N t = G t * (M t + N t) + d * N t := by ring
          _ ≤ G t * (M t + N t) + d * M t := by gcongr
          _ = _ := by ring
    · exact ENNReal.mul_lt_mul_right (hp t0).ne' hG0 iMN
  refine lt_of_add_le_add (m := ∫⁻ t in Icc (-1:ℝ) 1, G t * M t)
    (n := ∫⁻ t in Icc (-1:ℝ) 1, G t * N t) ?_ cmp hfin
  rw [← lintegral_add_left (f := fun t => G t * ENNReal.ofReal (B t)) (hG.mul hB.ennreal_ofReal),
    ← lintegral_add_left (f := fun t => G t * ENNReal.ofReal (A t)) (hG.mul hA.ennreal_ofReal)]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (by linarith [hB1 t]) (by positivity),
    ← ENNReal.ofReal_add (hA0 t) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  have := h t (abs_le.2 ht)
  linarith

end PlaneSections
end

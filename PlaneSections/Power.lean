module

public import Mathlib

@[expose] public section

/-!
# Pointwise inequalities for the transport argument
-/

namespace PlaneSections

/-- The endpoint `q = 5/2`. -/
theorem endpoint_poly {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : u ≠ w) :
    32 * u ^ 2 * w ^ 2 * (u ^ 3 + w ^ 3) < (u + w) ^ 5 * (u ^ 2 + w ^ 2) := by
  have hd : 0 < (u - w) ^ 4 := by
    have : u - w ≠ 0 := sub_ne_zero.2 h
    positivity
  have h2 : 0 < 5 * (u + w) ^ 2 - 3 * (u - w) ^ 2 := by nlinarith [mul_pos hu hw]
  have h3 := mul_pos (mul_pos (add_pos hu hw) hd) h2
  nlinarith [h3]

/-- The endpoint inequality in divided form. -/
theorem endpoint_div {u w : ℝ} (hu : 0 < u) (hw : 0 < w) (h : u ≠ w) :
    u ^ 3 + w ^ 3 < ((u + w) / 2) ^ 5 * ((u ^ 2)⁻¹ + (w ^ 2)⁻¹) := by
  have e : ((u + w) / 2) ^ 5 * ((u ^ 2)⁻¹ + (w ^ 2)⁻¹)
      = (u + w) ^ 5 * (u ^ 2 + w ^ 2) / (32 * u ^ 2 * w ^ 2) := by
    field_simp; ring
  rw [e, lt_div_iff₀ (by positivity)]
  have := endpoint_poly hu hw h
  linarith

/-- Two-term Hölder inequality. -/
theorem holder_two {a b c d θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    a ^ (1 - θ) * c ^ θ + b ^ (1 - θ) * d ^ θ ≤ (a + b) ^ (1 - θ) * (c + d) ^ θ := by
  have hX : 0 < a + b := by positivity
  have hY : 0 < c + d := by positivity
  have g : ∀ x y : ℝ, 0 < x → 0 < y →
      x ^ (1-θ) * y ^ θ ≤ ((1-θ) * (x/(a+b)) + θ * (y/(c+d))) * ((a+b) ^ (1-θ) * (c+d) ^ θ) := by
    intro x y hx hy
    have := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0
      (div_pos hx hX).le (div_pos hy hY).le (by ring)
    rw [Real.div_rpow hx.le hX.le, Real.div_rpow hy.le hY.le, div_mul_div_comm,
      div_le_iff₀ (by positivity)] at this
    exact this
  calc _ ≤ _ := add_le_add (g a c ha hc) (g b d hb hd)
    _ = ((1-θ) * ((a+b)/(a+b)) + θ * ((c+d)/(c+d))) * ((a+b) ^ (1-θ) * (c+d) ^ θ) := by ring
    _ = _ := by rw [div_self hX.ne', div_self hY.ne']; ring

/-- The pointwise inequality behind the equal volume midpoint estimate for `0 < q ≤ 5/2`.
Here `A` and `B` are the areas of corresponding sections. -/
theorem section_power_lt {A B q : ℝ} (hA : 0 < A) (hB : 0 < B) (h : A ≠ B)
    (hq : 0 < q) (hq' : q ≤ 5 / 2) :
    (A ^ q * A⁻¹ + B ^ q * B⁻¹) / 2
      < (((√A + √B) / 2) ^ 2) ^ q * ((A⁻¹ + B⁻¹) / 2) := by
  set u := √A with hu'
  set w := √B with hw'
  have hu : 0 < u := Real.sqrt_pos.2 hA
  have hw : 0 < w := Real.sqrt_pos.2 hB
  have eA : A = u ^ 2 := (Real.sq_sqrt hA.le).symm
  have eB : B = w ^ 2 := (Real.sq_sqrt hB.le).symm
  have huw : u ≠ w := fun h' => h (by rw [eA, eB, h'])
  have hθ0 : 0 < 2 * q / 5 := by positivity
  have hθ1 : 2 * q / 5 ≤ 1 := by linarith
  set θ := 2 * q / 5
  have hqθ : q = 5 / 2 * θ := by simp only [θ]; ring
  have term : ∀ x : ℝ, 0 < x → (x ^ 2) ^ q * (x ^ 2)⁻¹ = ((x ^ 2)⁻¹) ^ (1 - θ) * (x ^ 3) ^ θ := by
    intro x hx
    rw [← Real.rpow_natCast x 2, ← Real.rpow_natCast x 3, ← Real.rpow_neg hx.le,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx,
      ← Real.rpow_add hx, hqθ]
    congr 1; push_cast; ring
  have hs : 0 < (u ^ 2)⁻¹ + (w ^ 2)⁻¹ := by positivity
  have hm : 0 < (u + w) / 2 := by positivity
  have k1 := holder_two (a := (u^2)⁻¹) (b := (w^2)⁻¹) (c := u^3) (d := w^3) (θ := θ)
    (by positivity) (by positivity) (by positivity) (by positivity) hθ0.le hθ1
  have k2 : (u^3 + w^3) ^ θ < (((u + w) / 2) ^ 5 * ((u ^ 2)⁻¹ + (w ^ 2)⁻¹)) ^ θ :=
    Real.rpow_lt_rpow (by positivity) (endpoint_div hu hw huw) hθ0
  have k3 : ((u ^ 2)⁻¹ + (w ^ 2)⁻¹) ^ (1 - θ) * (((u + w) / 2) ^ 5 * ((u ^ 2)⁻¹ + (w ^ 2)⁻¹)) ^ θ
      = (((u + w) / 2) ^ 2) ^ q * ((u ^ 2)⁻¹ + (w ^ 2)⁻¹) := by
    rw [Real.mul_rpow (by positivity) hs.le, mul_left_comm, ← Real.rpow_add hs]
    have : 1 - θ + θ = 1 := by ring
    rw [this, Real.rpow_one, ← Real.rpow_natCast ((u + w) / 2) 5, ← Real.rpow_natCast ((u + w) / 2) 2,
      ← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le, hqθ]
    congr 2; push_cast; ring
  have k4 := mul_lt_mul_of_pos_left k2 (Real.rpow_pos_of_pos hs (1 - θ))
  rw [k3] at k4
  rw [eA, eB, term u hu, term w hw]
  linarith

/-- The case of the volume itself, for any weight. -/
theorem section_volume_lt {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (h : A ≠ B)
    (h0 : 0 < t) (h1 : t < 1) :
    1 < ((1 - t) * √A + t * √B) ^ 2 * ((1 - t) * A⁻¹ + t * B⁻¹) := by
  set u := √A with hu'
  set w := √B with hw'
  have hu : 0 < u := Real.sqrt_pos.2 hA
  have hw : 0 < w := Real.sqrt_pos.2 hB
  have eA : A = u ^ 2 := (Real.sq_sqrt hA.le).symm
  have eB : B = w ^ 2 := (Real.sq_sqrt hB.le).symm
  have huw : u ≠ w := fun h' => h (by rw [eA, eB, h'])
  have hs : 0 < 1 - t := by linarith
  -- Cauchy-Schwarz twice through the harmonic mean
  have a1 : 1 < ((1 - t) * u + t * w) * ((1 - t) * u⁻¹ + t * w⁻¹) := by
    have : ((1 - t) * u + t * w) * ((1 - t) * u⁻¹ + t * w⁻¹)
        = 1 + (1 - t) * t * ((u - w) ^ 2 / (u * w)) := by field_simp; ring
    rw [this]
    have : 0 < (u - w) ^ 2 := by have := sub_ne_zero.2 huw; positivity
    have : 0 < (1 - t) * t * ((u - w) ^ 2 / (u * w)) := by positivity
    linarith
  have a2 : ((1 - t) * u⁻¹ + t * w⁻¹) ^ 2 ≤ (1 - t) * (u ^ 2)⁻¹ + t * (w ^ 2)⁻¹ := by
    have : (1 - t) * (u ^ 2)⁻¹ + t * (w ^ 2)⁻¹ - ((1 - t) * u⁻¹ + t * w⁻¹) ^ 2
        = (1 - t) * t * (u⁻¹ - w⁻¹) ^ 2 := by simp only [← inv_pow]; ring
    have : 0 ≤ (1 - t) * t * (u⁻¹ - w⁻¹) ^ 2 := by positivity
    linarith
  rw [eA, eB]
  calc 1 < (((1 - t) * u + t * w) * ((1 - t) * u⁻¹ + t * w⁻¹)) ^ 2 := by
        exact one_lt_pow₀ a1 two_ne_zero
    _ = ((1 - t) * u + t * w) ^ 2 * ((1 - t) * u⁻¹ + t * w⁻¹) ^ 2 := by ring
    _ ≤ _ := by gcongr

end PlaneSections
end

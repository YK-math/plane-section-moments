module

public import Mathlib
public import PlaneSections.Frame

@[expose] public section

/-!
# From equal volume midpoints to concavity along the whole segment
-/

open MeasureTheory Set Module Topology Metric
open scoped Pointwise ENNReal

namespace PlaneSections

/-- A homogeneous, monotone and translation invariant functional on bodies that satisfies the
midpoint inequality for pairs of equal volume, strictly unless the bodies are translates. -/
structure Admissible (J : Set E3 → ℝ) (h : ℝ) : Prop where
  one_le : 1 ≤ h
  pos : ∀ {K}, Body K → 0 < J K
  mono : ∀ {K L}, Body K → Body L → K ⊆ L → J K ≤ J L
  smul : ∀ {K} {s : ℝ}, Body K → 0 < s → J (s • K) = s ^ h * J K
  vadd : ∀ {K} (c : E3), Body K → J (c +ᵥ K) = J K
  mid : ∀ {K L}, Body K → Body L → volume.real K = volume.real L →
    (J K + J L) / 2 ≤ J (mix (1/2) K L)
  mid_lt : ∀ {K L}, Body K → Body L → volume.real K = volume.real L → (¬ ∃ c : E3, L = c +ᵥ K) →
    (J K + J L) / 2 < J (mix (1/2) K L)

/-- A continuous function that lies above each chord at some interior point is concave. -/
theorem concave_of_chords {Y : ℝ → ℝ} (hc : ContinuousOn Y (Icc 0 1))
    (H : ∀ s r, 0 ≤ s → s < r → r ≤ 1 → ∃ τ ∈ Ioo s r, (r - τ) * Y s + (τ - s) * Y r ≤ (r - s) * Y τ)
    {s x r : ℝ} (hs : 0 ≤ s) (hsx : s < x) (hxr : x < r) (hr : r ≤ 1) :
    (r - x) * Y s + (x - s) * Y r ≤ (r - s) * Y x := by
  by_contra hcon
  push Not at hcon
  set D : ℝ → ℝ := fun z => (r - s) * Y z - ((r - z) * Y s + (z - s) * Y r) with hD
  have hDc : ContinuousOn D (Icc s r) := by
    have : ContinuousOn Y (Icc s r) := hc.mono (Icc_subset_Icc hs hr)
    exact (continuousOn_const.mul this).sub (by fun_prop)
  have hDx : D x < 0 := by simp only [hD]; linarith
  have hDs : D s = 0 := by simp only [hD]; ring
  have hDr : D r = 0 := by simp only [hD]; ring
  have cA : IsCompact (Icc s x ∩ D ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset ((hDc.mono (Icc_subset_Icc_right hxr.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  have cB : IsCompact (Icc x r ∩ D ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset ((hDc.mono (Icc_subset_Icc_left hsx.le)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  have nA : (Icc s x ∩ D ⁻¹' Ici 0).Nonempty := ⟨s, left_mem_Icc.2 hsx.le, hDs.ge⟩
  have nB : (Icc x r ∩ D ⁻¹' Ici 0).Nonempty := ⟨r, right_mem_Icc.2 hxr.le, hDr.ge⟩
  have mA := cA.sSup_mem nA
  have mB := cB.sInf_mem nB
  set s' := sSup (Icc s x ∩ D ⁻¹' Ici 0) with hs'
  set r' := sInf (Icc x r ∩ D ⁻¹' Ici 0) with hr'
  have a1 : s' < x := lt_of_le_of_ne mA.1.2 (fun h => by
    have := mA.2; rw [h] at this; exact absurd hDx (not_lt.2 this))
  have b1 : x < r' := lt_of_le_of_ne mB.1.1 (fun h => by
    have := mB.2; rw [← h] at this; exact absurd hDx (not_lt.2 this))
  obtain ⟨τ, hτ, hch⟩ := H s' r' (hs.trans mA.1.1) (a1.trans b1) (mB.1.2.trans hr)
  have hneg : D τ < 0 := by
    by_contra hge
    rcases le_total τ x with h | h
    · have : τ ≤ s' := le_csSup cA.bddAbove ⟨⟨mA.1.1.trans hτ.1.le, h⟩, not_lt.1 hge⟩
      exact absurd hτ.1 (not_lt.2 this)
    · have : r' ≤ τ := csInf_le cB.bddBelow ⟨⟨h, hτ.2.le.trans mB.1.2⟩, not_lt.1 hge⟩
      exact absurd hτ.2 (not_lt.2 this)
  have e : (r' - s') * D τ = (r - s) * ((r' - s') * Y τ - ((r' - τ) * Y s' + (τ - s') * Y r'))
      + (r' - τ) * D s' + (τ - s') * D r' := by simp only [hD]; ring
  have p1 : 0 ≤ (r' - τ) * D s' := mul_nonneg (by linarith [hτ.2]) mA.2
  have p2 : 0 ≤ (τ - s') * D r' := mul_nonneg (by linarith [hτ.1]) mB.2
  have p3 : 0 ≤ (r - s) * ((r' - s') * Y τ - ((r' - τ) * Y s' + (τ - s') * Y r')) :=
    mul_nonneg (by linarith) (by linarith)
  have p4 : (r' - s') * D τ < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
  linarith

theorem mix_mix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : Set V}
    (hK : Convex ℝ K) (hL : Convex ℝ L) {α β s r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : s ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    mix (1/2) (α • mix s K L) (β • mix r K L)
      = ((α + β) / 2) • mix ((α * s + β * r) / (α + β)) K L := by
  have h1 : 0 ≤ 1 - s := by linarith [hs.2]
  have h2 : 0 ≤ 1 - r := by linarith [hr.2]
  have h3 := hs.1
  have h4 := hr.1
  simp only [mix, smul_add, smul_smul]
  rw [add_add_add_comm, ← hK.add_smul (by norm_num; positivity) (by positivity),
    ← hL.add_smul (by norm_num; positivity) (by positivity)]
  congr 2
  · field_simp; ring
  · field_simp; ring

theorem smul_vadd_set' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : ℝ) (c : V)
    (S : Set V) : (s • c) +ᵥ s • S = s • (c +ᵥ S) := by
  simp only [← image_smul, ← image_vadd, image_image, vadd_eq_add, smul_add]

theorem exists_unit_volume {K : Set E3} (hK : Body K) :
    ∃ α : ℝ, 0 < α ∧ volume.real (α • K) = 1 := by
  have hp := hK.real_pos volume
  refine ⟨(volume.real K) ^ (-(1/3) : ℝ), by positivity, ?_⟩
  rw [Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (by positivity)]
  change _ * volume.real K = 1
  have : finrank ℝ E3 = 3 := by simp
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ hp.ne']

theorem Body.vadd {K : Set E3} (hK : Body K) (c : E3) : Body (c +ᵥ K) where
  convex := hK.convex.vadd c
  compact := hK.compact.vadd c
  int := by rw [interior_vadd]; exact hK.int.vadd_set

variable {J : Set E3 → ℝ} {h : ℝ}

/-- The chord inequality at one interior point, strict for nonhomothetic bodies. -/
theorem Admissible.chord (A : Admissible J h) {K L : Set E3} (hK : Body K) (hL : Body L)
    {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ 1) :
    ∃ τ ∈ Ioo s r, ((r - τ) * J (mix s K L) ^ h⁻¹ + (τ - s) * J (mix r K L) ^ h⁻¹
        ≤ (r - s) * J (mix τ K L) ^ h⁻¹) ∧
      ((¬ ∃ a : ℝ, 0 < a ∧ ∃ c : E3, mix r K L = c +ᵥ a • mix s K L) →
        (r - τ) * J (mix s K L) ^ h⁻¹ + (τ - s) * J (mix r K L) ^ h⁻¹
          < (r - s) * J (mix τ K L) ^ h⁻¹) := by
  have hh : 0 < h := zero_lt_one.trans_le A.one_le
  have bs := hK.mix hL hs (hsr.le.trans hr)
  have br := hK.mix hL (hs.trans hsr.le) hr
  obtain ⟨α, hα, vα⟩ := exists_unit_volume bs
  obtain ⟨β, hβ, vβ⟩ := exists_unit_volume br
  have hab : 0 < α + β := by positivity
  set τ := (α * s + β * r) / (α + β) with hτ
  have hτs : τ - s = β * (r - s) / (α + β) := by rw [hτ]; field_simp; ring
  have hrτ : r - τ = α * (r - s) / (α + β) := by rw [hτ]; field_simp; ring
  have hsr' : 0 < r - s := by linarith
  have h1 : 0 < τ - s := by rw [hτs]; positivity
  have h2 : 0 < r - τ := by rw [hrτ]; positivity
  have bτ := hK.mix hL (t := τ) (by linarith) (by linarith)
  refine ⟨τ, ⟨by linarith, by linarith⟩, ?_⟩
  set Ys := J (mix s K L) ^ h⁻¹ with hYs
  set Yr := J (mix r K L) ^ h⁻¹ with hYr
  set Yt := J (mix τ K L) ^ h⁻¹ with hYt
  have pw : ∀ {x : ℝ}, 0 < x → (x ^ h⁻¹) ^ h = x := fun hx => by
    rw [← Real.rpow_mul hx.le, inv_mul_cancel₀ hh.ne', Real.rpow_one]
  have ps : 0 < Ys := Real.rpow_pos_of_pos (A.pos bs) _
  have pr : 0 < Yr := Real.rpow_pos_of_pos (A.pos br) _
  have pt : 0 < Yt := Real.rpow_pos_of_pos (A.pos bτ) _
  have eJs : J (α • mix s K L) = (α * Ys) ^ h := by
    rw [A.smul bs hα, Real.mul_rpow hα.le ps.le, hYs, pw (A.pos bs)]
  have eJr : J (β • mix r K L) = (β * Yr) ^ h := by
    rw [A.smul br hβ, Real.mul_rpow hβ.le pr.le, hYr, pw (A.pos br)]
  have eJt : J (mix (1/2) (α • mix s K L) (β • mix r K L)) = ((α + β) / 2 * Yt) ^ h := by
    rw [mix_mix hK.convex hL.convex hα hβ ⟨hs, by linarith⟩ ⟨by linarith, hr⟩,
      A.smul bτ (by positivity), Real.mul_rpow (by positivity) pt.le, hYt, pw (A.pos bτ)]
  have conv : ((α * Ys + β * Yr) / 2) ^ h ≤ ((α * Ys) ^ h + (β * Yr) ^ h) / 2 := by
    have cv : ConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ h) := convexOn_rpow A.one_le
    have := cv.2 (show α * Ys ∈ Ici (0:ℝ) from (mul_pos hα ps).le)
      (show β * Yr ∈ Ici (0:ℝ) from (mul_pos hβ pr).le) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    calc _ = (1/2 * (α * Ys) + 1/2 * (β * Yr)) ^ h := by congr 1; ring
      _ ≤ _ := this
      _ = _ := by ring
  have conclude_le : (α * Ys + β * Yr) / 2 ≤ (α + β) / 2 * Yt →
      (r - τ) * Ys + (τ - s) * Yr ≤ (r - s) * Yt := by
    intro hle
    rw [hτs, hrτ]
    have : α * (r - s) / (α + β) * Ys + β * (r - s) / (α + β) * Yr
        = 2 * (r - s) / (α + β) * ((α * Ys + β * Yr) / 2) := by ring
    rw [this]
    calc _ ≤ 2 * (r - s) / (α + β) * ((α + β) / 2 * Yt) := by gcongr
      _ = _ := by field_simp
  have conclude_lt : (α * Ys + β * Yr) / 2 < (α + β) / 2 * Yt →
      (r - τ) * Ys + (τ - s) * Yr < (r - s) * Yt := by
    intro hle
    rw [hτs, hrτ]
    have : α * (r - s) / (α + β) * Ys + β * (r - s) / (α + β) * Yr
        = 2 * (r - s) / (α + β) * ((α * Ys + β * Yr) / 2) := by ring
    rw [this]
    calc _ < 2 * (r - s) / (α + β) * ((α + β) / 2 * Yt) := by gcongr
      _ = _ := by field_simp
  constructor
  · apply conclude_le
    have hm := A.mid (bs.smul hα) (br.smul hβ) (vα.trans vβ.symm)
    rw [eJs, eJr, eJt] at hm
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hh).1 (conv.trans hm)
  · intro hnot
    apply conclude_lt
    have hm := A.mid_lt (bs.smul hα) (br.smul hβ) (vα.trans vβ.symm) (by
      rintro ⟨c, hc⟩
      apply hnot
      refine ⟨β⁻¹ * α, by positivity, β⁻¹ • c, ?_⟩
      rw [mul_smul, smul_vadd_set', ← hc, inv_smul_smul₀ hβ.ne'])
    rw [eJs, eJr, eJt] at hm
    exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity) hh).1 (conv.trans_lt hm)

end PlaneSections
end

module

public import Mathlib

@[expose] public section

/-!
# The quantile function of a positive continuous density on an interval
-/

open MeasureTheory Set Filter Topology

namespace PlaneSections

/-- The inverse of the normalized cumulative mass. -/
theorem exists_quantile {A : ℝ → ℝ} {lo hi : ℝ} (hlh : lo < hi)
    (hc : ContinuousOn A (Ioo lo hi)) (hp : ∀ r ∈ Ioo lo hi, 0 < A r)
    (hi' : IntegrableOn A (Icc lo hi)) {V : ℝ} (hV : ∫ r in lo..hi, A r = V) :
    0 < V ∧ ∃ a : ℝ → ℝ, (∀ l ∈ Ioo (0:ℝ) 1, a l ∈ Ioo lo hi ∧ HasDerivAt a (V * (A (a l))⁻¹) l) ∧
      StrictMonoOn a (Ioo 0 1) ∧ a '' Ioo 0 1 = Ioo lo hi := by
  have hii : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, IntervalIntegrable A volume x y := by
    intro x hx y hy
    refine (hi'.mono_set ?_).intervalIntegrable
    exact (convex_Icc lo hi).ordConnected.uIcc_subset hx hy
  have hl : lo ∈ Icc lo hi := left_mem_Icc.2 hlh.le
  have hh : hi ∈ Icc lo hi := right_mem_Icc.2 hlh.le
  set P : ℝ → ℝ := fun r => ∫ x in lo..r, A x with hP
  have hPc : ContinuousOn P (Icc lo hi) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := lo) (b := hi) (f := A)
      (μ := volume) (by rwa [uIcc_of_le hlh.le])
    rwa [uIcc_of_le hlh.le] at this
  have hmono : StrictMonoOn P (Icc lo hi) := by
    intro x hx y hy hxy
    have h1 : P y - P x = ∫ r in x..y, A r :=
      intervalIntegral.integral_interval_sub_left (hii _ hl _ hy) (hii _ hl _ hx)
    have h2 : 0 < ∫ r in x..y, A r :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hii _ hx _ hy)
        (fun r hr => hp r ⟨hx.1.trans_lt hr.1, hr.2.trans_le hy.2⟩) hxy
    linarith
  have hP0 : P lo = 0 := by simp [hP]
  have hP1 : P hi = V := hV
  have hV0 : 0 < V := by rw [← hP0, ← hP1]; exact hmono hl hh hlh
  refine ⟨hV0, ?_⟩
  set G : ℝ → ℝ := fun r => P r / V with hG
  have hGc : ContinuousOn G (Icc lo hi) := hPc.div_const V
  have hGm : StrictMonoOn G (Icc lo hi) := fun x hx y hy h => by
    exact div_lt_div_of_pos_right (hmono hx hy h) hV0
  have hG0 : G lo = 0 := by simp [hG, hP0]
  have hG1 : G hi = 1 := by simp [hG, hP1, hV0.ne']
  have hGd : ∀ r ∈ Ioo lo hi, HasDerivAt G (A r / V) r := by
    intro r hr
    have hnhds : Ioo lo hi ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
    refine HasDerivAt.div_const ?_ V
    exact intervalIntegral.integral_hasDerivAt_right (hii _ hl _ (Ioo_subset_Icc_self hr))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc.continuousAt hnhds)
  have hex : ∀ l ∈ Ioo (0:ℝ) 1, ∃ r ∈ Ioo lo hi, G r = l := by
    intro l hl'
    have := intermediate_value_Ioo hlh.le hGc
    rw [hG0, hG1] at this
    exact this hl'
  choose! a ha haG using hex
  have hmaps : ∀ r ∈ Ioo lo hi, G r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨hG0 ▸ hGm hl (Ioo_subset_Icc_self hr) hr.1, hG1 ▸ hGm (Ioo_subset_Icc_self hr) hh hr.2⟩
  have hinv : ∀ r ∈ Ioo lo hi, a (G r) = r := fun r hr =>
    hGm.injOn (Ioo_subset_Icc_self (ha _ (hmaps r hr))) (Ioo_subset_Icc_self hr)
      (haG _ (hmaps r hr))
  have ham : StrictMonoOn a (Ioo 0 1) := by
    intro x hx y hy hxy
    by_contra hcon
    have := hGm.monotoneOn (Ioo_subset_Icc_self (ha y hy)) (Ioo_subset_Icc_self (ha x hx))
      (not_lt.1 hcon)
    rw [haG x hx, haG y hy] at this
    linarith
  have him : a '' Ioo 0 1 = Ioo lo hi := by
    ext r; constructor
    · rintro ⟨l, hl', rfl⟩; exact ha l hl'
    · intro hr; exact ⟨G r, hmaps r hr, hinv r hr⟩
  refine ⟨a, fun l hl' => ⟨ha l hl', ?_⟩, ham, him⟩
  have hca : ContinuousAt a l := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds ham.monotoneOn
      (Ioo_mem_nhds hl'.1 hl'.2) ?_
    rw [him]; exact Ioo_mem_nhds (ha l hl').1 (ha l hl').2
  have hAp := hp _ (ha l hl')
  have := HasDerivAt.of_local_left_inverse hca (hGd _ (ha l hl')) (by positivity)
    (by filter_upwards [Ioo_mem_nhds hl'.1 hl'.2] with y hy using haG y hy)
  convert this using 1
  field_simp

end PlaneSections
end

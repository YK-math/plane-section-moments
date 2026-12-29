module

public import Mathlib
public import PlaneSections.SectionCore

@[expose] public section

/-!
# Mixing of superlevel sets and the layer-cake integral

Let `h₁, h₂, h₃` be nonincreasing on `[0, ∞)`, where `h₁(0) = h₂(0) = W`, and suppose that
`z < h₁ r` and `z < h₂ u` imply `z < h₃ ((r + u) / 2)`. Then
`(∫ h₁ + ∫ h₂) / 2 ≤ ∫ h₃`, and the inequality is strict if `h₃` exceeds `W` somewhere on `(0, ∞)`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace PlaneSections

/-- Nonincreasing nonnegative functions on `[0, ∞)` with bounded support. -/
structure Layered (h : ℝ → ℝ) : Prop where
  anti : AntitoneOn h (Ici 0)
  nonneg : ∀ r, 0 ≤ h r
  bdd : ∃ B, 0 ≤ B ∧ ∀ r, B < r → h r = 0

/-- The length of the superlevel set `{r ≥ 0 | z < h r}`. -/
noncomputable def top (h : ℝ → ℝ) (z : ℝ) : ℝ := sSup {r | 0 ≤ r ∧ z < h r}

namespace Layered
variable {h : ℝ → ℝ}

theorem bddAbove (H : Layered h) {z : ℝ} (hz : 0 ≤ z) : BddAbove {r | 0 ≤ r ∧ z < h r} := by
  obtain ⟨B, -, hB⟩ := H.bdd
  refine ⟨B, fun r hr => ?_⟩
  by_contra hlt
  have := hB r (not_le.1 hlt)
  have := hr.2
  linarith

theorem heightCut (H : Layered h) {z : ℝ} (hz : 0 ≤ z) (hz' : z < h 0) :
    HeightCut (fun r => 0 ≤ r ∧ z < h r) (top h z) :=
  ⟨fun _ hx => le_csSup (H.bddAbove hz) hx,
    fun _ hx => exists_lt_of_lt_csSup (s := {r | 0 ≤ r ∧ z < h r}) ⟨0, le_rfl, hz'⟩ hx⟩

theorem top_nonneg (h : ℝ → ℝ) (z : ℝ) : 0 ≤ top h z := Real.sSup_nonneg fun _ hx => hx.1

theorem top_zero (H : Layered h) {z : ℝ} (hz : h 0 ≤ z) : top h z = 0 := by
  have : {r | 0 ≤ r ∧ z < h r} = ∅ := by
    ext r
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hr
    exact (H.anti self_mem_Ici hr hr).trans hz
  rw [top, this, Real.sSup_empty]

theorem top_anti (H : Layered h) : AntitoneOn (top h) (Ioi 0) := by
  intro z hz z' _ hzz
  rcases (({r | 0 ≤ r ∧ z' < h r}) : Set ℝ).eq_empty_or_nonempty with he | hne
  · rw [top, he, Real.sSup_empty]; exact top_nonneg _ _
  · exact csSup_le_csSup (H.bddAbove (le_of_lt hz)) hne fun r hr => ⟨hr.1, lt_of_le_of_lt hzz hr.2⟩

theorem measure_superlevel (H : Layered h) {z : ℝ} (hz : 0 ≤ z) :
    (volume.restrict (Ioi 0)) {r | z < h r} = ENNReal.ofReal (top h z) := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine le_antisymm ?_ ?_
  · refine (measure_mono (t := Icc 0 (top h z)) ?_).trans (by simp)
    intro r hr
    have hm : r ∈ {r | 0 ≤ r ∧ z < h r} := ⟨le_of_lt hr.2, hr.1⟩
    exact ⟨le_of_lt hr.2, le_csSup (H.bddAbove hz) hm⟩
  · refine le_trans (by simp) (measure_mono (s := Ioo 0 (top h z)) fun r hr => ?_)
    rcases lt_or_ge z (h 0) with hz' | hz'
    · obtain ⟨y, hy, hry⟩ := (H.heightCut hz hz').2 r hr.2
      exact ⟨hy.2.trans_le (H.anti (le_of_lt hr.1) hy.1 hry.le), hr.1⟩
    · rw [H.top_zero hz'] at hr
      exact absurd (hr.1.trans hr.2) (lt_irrefl _)

theorem aemeasurable (H : Layered h) : AEMeasurable h (volume.restrict (Ioi 0)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (H.anti.mono Ioi_subset_Ici_self)

theorem aemeasurable_top (H : Layered h) :
    AEMeasurable (fun z => ENNReal.ofReal (top h z)) (volume.restrict (Ioi 0)) :=
  (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi H.top_anti).ennreal_ofReal

theorem layer (H : Layered h) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h r)
    = ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (top h z) := by
  rw [lintegral_eq_lintegral_meas_lt _ (Filter.Eventually.of_forall H.nonneg) H.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun z hz => H.measure_superlevel (le_of_lt hz)

theorem lintegral_ne_top (H : Layered h) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h r) ≠ ∞ := by
  obtain ⟨B, hB0, hB⟩ := H.bdd
  have hle : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h r)
      ≤ ∫⁻ r, (Icc 0 B).indicator (fun _ => ENNReal.ofReal (h 0)) r := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hr]
      rcases le_or_gt r B with h1 | h1
      · rw [indicator_of_mem (show r ∈ Icc 0 B from ⟨le_of_lt hr, h1⟩)]
        exact ENNReal.ofReal_le_ofReal (H.anti self_mem_Ici (le_of_lt hr) (le_of_lt hr))
      · rw [hB r h1]; simp
    · rw [indicator_of_notMem hr]; exact zero_le
  refine (hle.trans_lt ?_).ne
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

end Layered

theorem layer_mix {h₁ h₂ h₃ : ℝ → ℝ} (H₁ : Layered h₁) (H₂ : Layered h₂) (H₃ : Layered h₃)
    {W : ℝ} (e₁ : h₁ 0 = W) (e₂ : h₂ 0 = W)
    (mix : ∀ z r u, 0 ≤ z → 0 ≤ r → 0 ≤ u → z < h₁ r → z < h₂ u →
      z < h₃ (1/2 * r + 1/2 * u)) :
    ((∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₁ r)) + ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₂ r)) / 2
      ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₃ r) ∧
    ((∃ r > 0, W < h₃ r) →
    ((∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₁ r)) + ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₂ r)) / 2
      < ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₃ r)) := by
  have fin : ((∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₁ r))
      + ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₂ r)) / 2 ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨H₁.lintegral_ne_top, H₂.lintegral_ne_top⟩) two_ne_zero
  have hW : 0 ≤ W := e₁ ▸ H₁.nonneg 0
  have half : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (ENNReal.ofReal a + ENNReal.ofReal b) / 2 = ENNReal.ofReal (1/2 * a + 1/2 * b) := by
    intro a b ha hb
    rw [← ENNReal.ofReal_add ha hb, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1; ring
  have eq : ((∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₁ r))
      + ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (h₂ r)) / 2
      = ∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal (1/2 * top h₁ z + 1/2 * top h₂ z) := by
    rw [H₁.layer, H₂.layer, ← lintegral_add_left' H₁.aemeasurable_top, div_eq_mul_inv,
      ← lintegral_mul_const' _ _ (by simp)]
    refine lintegral_congr fun z => ?_
    rw [← half _ _ (Layered.top_nonneg _ _) (Layered.top_nonneg _ _), div_eq_mul_inv]
  have key : ∀ z : ℝ, 0 < z → 1/2 * top h₁ z + 1/2 * top h₂ z ≤ top h₃ z := by
    intro z hz
    rcases lt_or_ge z W with h | h
    · have h30 : z < h₃ 0 := by
        have := mix z 0 0 hz.le le_rfl le_rfl (e₁ ▸ h) (e₂ ▸ h)
        simpa using this
      refine quantile_mix (H₁.heightCut hz.le (e₁ ▸ h)) (H₂.heightCut hz.le (e₂ ▸ h))
        (H₃.heightCut hz.le h30) (by norm_num) (by norm_num) (by norm_num) ?_
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨by positivity, mix z x y hz.le hx hy hx' hy'⟩
    · rw [H₁.top_zero (e₁ ▸ h), H₂.top_zero (e₂ ▸ h)]
      simpa using Layered.top_nonneg h₃ z
  have hle : ∀ᵐ z ∂(volume.restrict (Ioi (0:ℝ))),
      ENNReal.ofReal (1/2 * top h₁ z + 1/2 * top h₂ z) ≤ ENNReal.ofReal (top h₃ z) :=
    (ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun z hz => ENNReal.ofReal_le_ofReal (key z hz))
  rw [eq, H₃.layer]
  refine ⟨lintegral_mono_ae hle, ?_⟩
  rintro ⟨r, hr, hWr⟩
  rw [eq] at fin
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on H₃.aemeasurable_top fin hle
    (s := Ioo W (h₃ r)) ?_ (Filter.Eventually.of_forall fun z (hz : z ∈ Ioo W (h₃ r)) => ?_)
  · rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_left.2
      (fun z (hz : z ∈ Ioo W (h₃ r)) => lt_of_le_of_lt hW hz.1), Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hWr)).ne'
  · rw [H₁.top_zero (e₁ ▸ hz.1.le), H₂.top_zero (e₂ ▸ hz.1.le)]
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_ <;>
    · have : r ≤ top h₃ z := le_csSup (H₃.bddAbove (hW.trans hz.1.le)) ⟨hr.le, hz.2⟩
      linarith

end PlaneSections
end

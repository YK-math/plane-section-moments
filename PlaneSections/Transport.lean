module

public import Mathlib
public import PlaneSections.Slice
public import PlaneSections.Power
public import PlaneSections.Profile

@[expose] public section

/-!
# Transport between the area profiles of two bodies of the same volume
-/

open MeasureTheory Set Module Topology Filter
open scoped Pointwise ENNReal

namespace PlaneSections

variable {K L : Set (ℝ × (ℝ × ℝ))}

/-- The `q`-th moment of the area profile. -/
noncomputable def moment (q : ℝ) (K : Set (ℝ × (ℝ × ℝ))) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (area K r ^ q)

/-- The quantile functions of the two profiles and their interpolation. -/
structure Coupling (K L : Set (ℝ × (ℝ × ℝ))) (t V : ℝ) where
  (lo hi lo' hi' : ℝ)
  (a b : ℝ → ℝ)
  hV : 0 < V
  hK : Prod.fst '' K = Icc lo hi
  hL : Prod.fst '' L = Icc lo' hi'
  ha : ∀ l ∈ Ioo (0:ℝ) 1, a l ∈ Ioo lo hi ∧ HasDerivAt a (V * (area K (a l))⁻¹) l
  hb : ∀ l ∈ Ioo (0:ℝ) 1, b l ∈ Ioo lo' hi' ∧ HasDerivAt b (V * (area L (b l))⁻¹) l
  am : StrictMonoOn a (Ioo 0 1)
  bm : StrictMonoOn b (Ioo 0 1)
  ai : a '' Ioo 0 1 = Ioo lo hi
  bi : b '' Ioo 0 1 = Ioo lo' hi'
  pa : ∀ l ∈ Ioo (0:ℝ) 1, 0 < area K (a l)
  pb : ∀ l ∈ Ioo (0:ℝ) 1, 0 < area L (b l)
  ca : ContinuousOn (fun l => area K (a l)) (Ioo 0 1)
  cb : ContinuousOn (fun l => area L (b l)) (Ioo 0 1)

theorem exists_coupling (hK : Body K) (hL : Body L) (t : ℝ) {V : ℝ}
    (h1 : volume.real K = V) (h2 : volume.real L = V) : Nonempty (Coupling K L t V) := by
  obtain ⟨lo, hi, hlh, hI, hc, hp, hi1, hV⟩ := hK.profile
  obtain ⟨lo', hi', hlh', hI', hc', hp', hi1', hV'⟩ := hL.profile
  obtain ⟨hV0, a, ha, am, ai⟩ := exists_quantile hlh hc hp hi1 (hV.trans h1)
  obtain ⟨-, b, hb, bm, bi⟩ := exists_quantile hlh' hc' hp' hi1' (hV'.trans h2)
  exact ⟨{ lo := lo, hi := hi, lo' := lo', hi' := hi', a := a, b := b, hV := hV0, hK := hI
           hL := hI', ha := ha, hb := hb, am := am, bm := bm, ai := ai, bi := bi
           pa := fun l hl => hp _ (ha l hl).1, pb := fun l hl => hp' _ (hb l hl).1
           ca := hc.comp (fun l hl => (ha l hl).2.continuousAt.continuousWithinAt)
              (fun l hl => (ha l hl).1)
           cb := hc'.comp (fun l hl => (hb l hl).2.continuousAt.continuousWithinAt)
              (fun l hl => (hb l hl).1) }⟩

namespace Coupling
variable {t V : ℝ} (C : Coupling K L t V)

/-- The interpolated position. -/
def c (l : ℝ) : ℝ := (1 - t) * C.a l + t * C.b l

/-- Its speed. -/
noncomputable def c' (l : ℝ) : ℝ :=
  V * ((1 - t) * (area K (C.a l))⁻¹ + t * (area L (C.b l))⁻¹)

theorem hc {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) : HasDerivAt C.c (C.c' l) l := by
  have h : HasDerivAt C.c ((1 - t) * (V * (area K (C.a l))⁻¹) + t * (V * (area L (C.b l))⁻¹)) l :=
    ((C.ha l hl).2.const_mul (1 - t)).add ((C.hb l hl).2.const_mul t)
  refine h.congr_deriv ?_
  simp only [c']; ring

theorem cm (h0 : 0 < t) (h1 : t < 1) : StrictMonoOn C.c (Ioo 0 1) := by
  intro x hx y hy hxy
  have h2 := mul_lt_mul_of_pos_left (C.am hx hy hxy) (sub_pos.2 h1)
  have h3 := mul_lt_mul_of_pos_left (C.bm hx hy hxy) h0
  simp only [c]; linarith

theorem c'_pos (h0 : 0 < t) (h1 : t < 1) {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) : 0 < C.c' l := by
  have := C.pa l hl; have := C.pb l hl; have := C.hV; have := sub_pos.2 h1
  simp only [c']; positivity

theorem ci (h0 : 0 < t) (h1 : t < 1) :
    C.c '' Ioo 0 1 = Ioo ((1 - t) * C.lo + t * C.lo') ((1 - t) * C.hi + t * C.hi') := by
  have hs := sub_pos.2 h1
  ext r; constructor
  · rintro ⟨l, hl, rfl⟩
    have ha := (C.ha l hl).1; have hb := (C.hb l hl).1
    constructor
    · exact add_lt_add (mul_lt_mul_of_pos_left ha.1 hs) (mul_lt_mul_of_pos_left hb.1 h0)
    · exact add_lt_add (mul_lt_mul_of_pos_left ha.2 hs) (mul_lt_mul_of_pos_left hb.2 h0)
  · rintro ⟨hr1, hr2⟩
    have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have hlh : C.lo < C.hi := (C.ha _ hhalf).1.1.trans (C.ha _ hhalf).1.2
    have hlh' : C.lo' < C.hi' := (C.hb _ hhalf).1.1.trans (C.hb _ hhalf).1.2
    -- a parameter below
    obtain ⟨l1, hl1, hc1⟩ : ∃ l ∈ Ioo (0:ℝ) 1, C.c l ≤ r := by
      set e := min (r - ((1 - t) * C.lo + t * C.lo')) (min (C.hi - C.lo) (C.hi' - C.lo')) / 2
      have he : 0 < e := by
        have : 0 < min (r - ((1 - t) * C.lo + t * C.lo')) (min (C.hi - C.lo) (C.hi' - C.lo')) :=
          lt_min (by linarith) (lt_min (by linarith) (by linarith))
        positivity
      have e1 : 2 * e ≤ r - ((1 - t) * C.lo + t * C.lo') := by
        simp only [e]; linarith [min_le_left (r - ((1 - t) * C.lo + t * C.lo'))
          (min (C.hi - C.lo) (C.hi' - C.lo'))]
      have e2' : 2 * e ≤ min (C.hi - C.lo) (C.hi' - C.lo') := by
        simp only [e]; linarith [min_le_right (r - ((1 - t) * C.lo + t * C.lo'))
          (min (C.hi - C.lo) (C.hi' - C.lo'))]
      have e2 := e2'.trans (min_le_left _ _)
      have e3 := e2'.trans (min_le_right _ _)
      obtain ⟨x, hx, hxa⟩ : C.lo + e ∈ C.a '' Ioo 0 1 := by
        rw [C.ai]; constructor <;> linarith
      obtain ⟨y, hy, hyb⟩ : C.lo' + e ∈ C.b '' Ioo 0 1 := by
        rw [C.bi]; constructor <;> linarith
      have hm : min x y ∈ Ioo (0:ℝ) 1 := ⟨lt_min hx.1 hy.1, (min_le_left _ _).trans_lt hx.2⟩
      refine ⟨min x y, hm, ?_⟩
      have h2 := mul_le_mul_of_nonneg_left (C.am.monotoneOn hm hx (min_le_left _ _)) hs.le
      have h3 := mul_le_mul_of_nonneg_left (C.bm.monotoneOn hm hy (min_le_right _ _)) h0.le
      rw [hxa] at h2; rw [hyb] at h3
      simp only [c]; nlinarith
    obtain ⟨l2, hl2, hc2⟩ : ∃ l ∈ Ioo (0:ℝ) 1, r ≤ C.c l := by
      set e := min (((1 - t) * C.hi + t * C.hi') - r) (min (C.hi - C.lo) (C.hi' - C.lo')) / 2
      have he : 0 < e := by
        have : 0 < min (((1 - t) * C.hi + t * C.hi') - r) (min (C.hi - C.lo) (C.hi' - C.lo')) :=
          lt_min (by linarith) (lt_min (by linarith) (by linarith))
        positivity
      have e1 : 2 * e ≤ ((1 - t) * C.hi + t * C.hi') - r := by
        simp only [e]; linarith [min_le_left (((1 - t) * C.hi + t * C.hi') - r)
          (min (C.hi - C.lo) (C.hi' - C.lo'))]
      have e2' : 2 * e ≤ min (C.hi - C.lo) (C.hi' - C.lo') := by
        simp only [e]; linarith [min_le_right (((1 - t) * C.hi + t * C.hi') - r)
          (min (C.hi - C.lo) (C.hi' - C.lo'))]
      have e2 := e2'.trans (min_le_left _ _)
      have e3 := e2'.trans (min_le_right _ _)
      obtain ⟨x, hx, hxa⟩ : C.hi - e ∈ C.a '' Ioo 0 1 := by
        rw [C.ai]; constructor <;> linarith
      obtain ⟨y, hy, hyb⟩ : C.hi' - e ∈ C.b '' Ioo 0 1 := by
        rw [C.bi]; constructor <;> linarith
      have hm : max x y ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans_le (le_max_left _ _), max_lt hx.2 hy.2⟩
      refine ⟨max x y, hm, ?_⟩
      have h2 := mul_le_mul_of_nonneg_left (C.am.monotoneOn hx hm (le_max_left _ _)) hs.le
      have h3 := mul_le_mul_of_nonneg_left (C.bm.monotoneOn hy hm (le_max_right _ _)) h0.le
      rw [hxa] at h2; rw [hyb] at h3
      simp only [c]; nlinarith
    have hcc : ContinuousOn C.c (Ioo 0 1) := fun l hl => (C.hc hl).continuousAt.continuousWithinAt
    have := (isPreconnected_Ioo.image C.c hcc).ordConnected.out ⟨l1, hl1, rfl⟩ ⟨l2, hl2, rfl⟩
      ⟨hc1, hc2⟩
    exact this

theorem moment_left {q : ℝ} (hq : 0 < q) :
    moment q K = ∫⁻ l in Ioo (0:ℝ) 1,
      ENNReal.ofReal (V * (area K (C.a l) ^ q * (area K (C.a l))⁻¹)) := by
  have h1 : moment q K = ∫⁻ r in Ioo C.lo C.hi, ENNReal.ofReal (area K r ^ q) := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_indicator measurableSet_Icc, moment]
    congr 1; ext r
    by_cases hr : r ∈ Icc C.lo C.hi
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, area_eq_zero (by rwa [C.hK]), Real.zero_rpow hq.ne']; simp
  rw [h1, ← C.ai, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun l hl => (C.ha l hl).2.hasDerivWithinAt) C.am.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  have := C.pa l hl; have := C.hV
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity)]
  congr 1; ring

/-- The same coupling with the two bodies exchanged. -/
def symm : Coupling L K t V where
  lo := C.lo'
  hi := C.hi'
  lo' := C.lo
  hi' := C.hi
  a := C.b
  b := C.a
  hV := C.hV
  hK := C.hL
  hL := C.hK
  ha := C.hb
  hb := C.ha
  am := C.bm
  bm := C.am
  ai := C.bi
  bi := C.ai
  pa := C.pb
  pb := C.pa
  ca := C.cb
  cb := C.ca

theorem moment_right {q : ℝ} (hq : 0 < q) :
    moment q L = ∫⁻ l in Ioo (0:ℝ) 1,
      ENNReal.ofReal (V * (area L (C.b l) ^ q * (area L (C.b l))⁻¹)) :=
  C.symm.moment_left hq

theorem fst_mix (t : ℝ) : Prod.fst '' mix t K L = mix t (Prod.fst '' K) (Prod.fst '' L) := by
  ext r; constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mix_iff.1 hp
    exact mem_mix_iff.2 ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, rfl⟩
  · intro hr
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_mix_iff.1 hr
    exact ⟨_, mem_mix hx hy, rfl⟩

theorem moment_mix (h0 : 0 < t) (h1 : t < 1) {q : ℝ} (hq : 0 < q) :
    moment q (mix t K L) = ∫⁻ l in Ioo (0:ℝ) 1,
      ENNReal.ofReal (C.c' l * area (mix t K L) (C.c l) ^ q) := by
  have hs := sub_pos.2 h1
  have h2 : moment q (mix t K L) = ∫⁻ r in Ioo ((1 - t) * C.lo + t * C.lo')
      ((1 - t) * C.hi + t * C.hi'), ENNReal.ofReal (area (mix t K L) r ^ q) := by
    rw [setLIntegral_congr Ioo_ae_eq_Icc, ← lintegral_indicator measurableSet_Icc, moment]
    congr 1; ext r
    by_cases hr : r ∈ Icc ((1 - t) * C.lo + t * C.lo') ((1 - t) * C.hi + t * C.hi')
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, area_eq_zero, Real.zero_rpow hq.ne']; · simp
      rw [fst_mix, C.hK, C.hL]
      intro h; apply hr
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_mix_iff.1 h
      simp only [smul_eq_mul]
      constructor
      · exact add_le_add (mul_le_mul_of_nonneg_left hx.1 hs.le) (mul_le_mul_of_nonneg_left hy.1 h0.le)
      · exact add_le_add (mul_le_mul_of_nonneg_left hx.2 hs.le) (mul_le_mul_of_nonneg_left hy.2 h0.le)
  rw [h2, ← C.ci h0 h1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun l hl => (C.hc hl).hasDerivWithinAt) (C.cm h0 h1).injOn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (C.c'_pos h0 h1 hl)]

theorem le_area (hK : IsCompact K) (hL : IsCompact L) (h0 : 0 < t) (h1 : t < 1) {l : ℝ}
    (hl : l ∈ Ioo (0:ℝ) 1) :
    ((1 - t) * √(area K (C.a l)) + t * √(area L (C.b l))) ^ 2 ≤ area (mix t K L) (C.c l) :=
  area_mix hK hL h0.le h1.le (C.hK ▸ Ioo_subset_Icc_self (C.ha l hl).1)
    (C.hL ▸ Ioo_subset_Icc_self (C.hb l hl).1)

theorem aemeas (hK : IsCompact K) (hL : IsCompact L) (q : ℝ) :
    AEMeasurable (fun l => ENNReal.ofReal (C.c' l * area (mix t K L) (C.c l) ^ q))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hcc : ContinuousOn C.c (Ioo 0 1) := fun l hl => (C.hc hl).continuousAt.continuousWithinAt
  have h1 : AEMeasurable C.c (volume.restrict (Ioo (0:ℝ) 1)) := hcc.aemeasurable measurableSet_Ioo
  have h2 : ContinuousOn C.c' (Ioo 0 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.mul (C.ca.inv₀ fun l hl => (C.pa l hl).ne')
    · exact continuousOn_const.mul (C.cb.inv₀ fun l hl => (C.pb l hl).ne')
  exact ((h2.aemeasurable measurableSet_Ioo).mul
    (((measurable_area (isCompact_mix hK hL)).comp_aemeasurable h1).pow_const q)).ennreal_ofReal

/-- If the areas at corresponding positions agree, the profiles are translates. -/
theorem translate (h : ∀ l ∈ Ioo (0:ℝ) 1, area K (C.a l) = area L (C.b l)) :
    ∃ κ, C.lo' = C.lo + κ ∧ C.hi' = C.hi + κ ∧
      ∀ r ∈ Ioo C.lo C.hi, area L (r + κ) = area K r := by
  have hd : ∀ l ∈ Ioo (0:ℝ) 1, HasDerivAt (fun l => C.b l - C.a l) 0 l := by
    intro l hl
    have := (C.hb l hl).2.sub (C.ha l hl).2
    rwa [h l hl, sub_self] at this
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hconst : ∀ l ∈ Ioo (0:ℝ) 1, C.b l - C.a l = C.b (1/2) - C.a (1/2) := by
    intro l hl
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hl hhalf
  set κ := C.b (1/2) - C.a (1/2)
  have hb : ∀ l ∈ Ioo (0:ℝ) 1, C.b l = C.a l + κ := fun l hl => by linarith [hconst l hl]
  have hlh : C.lo < C.hi := (C.ha _ hhalf).1.1.trans (C.ha _ hhalf).1.2
  have hlh' : C.lo' < C.hi' := (C.hb _ hhalf).1.1.trans (C.hb _ hhalf).1.2
  have hI : Ioo C.lo' C.hi' = Ioo (C.lo + κ) (C.hi + κ) := by
    rw [← C.bi, ← image_add_const_Ioo, ← C.ai, image_image]
    exact image_congr hb
  have h1 := congrArg sInf hI
  have h2 := congrArg sSup hI
  rw [csInf_Ioo hlh', csInf_Ioo (by linarith)] at h1
  rw [csSup_Ioo hlh', csSup_Ioo (by linarith)] at h2
  refine ⟨κ, h1, h2, fun r hr => ?_⟩
  rw [← C.ai] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  rw [← hb l hl, h l hl]

/-- Equality almost everywhere is equality everywhere. -/
theorem areas_eq (h : ∀ᵐ l ∂(volume.restrict (Ioo (0:ℝ) 1)), area K (C.a l) = area L (C.b l)) :
    ∀ l ∈ Ioo (0:ℝ) 1, area K (C.a l) = area L (C.b l) :=
  Measure.eqOn_open_of_ae_eq h isOpen_Ioo C.ca C.cb

/-- The first step of the volume inequality. -/
theorem volume_step (hK : IsCompact K) (hL : IsCompact L) (h0 : 0 < t) (h1 : t < 1) {l : ℝ}
    (hl : l ∈ Ioo (0:ℝ) 1) :
    V ≤ C.c' l * area (mix t K L) (C.c l) ^ (1:ℝ) ∧
      (V = C.c' l * area (mix t K L) (C.c l) ^ (1:ℝ) → area K (C.a l) = area L (C.b l)) := by
  have hA := C.pa l hl
  have hB := C.pb l hl
  have hV := C.hV
  have hs := sub_pos.2 h1
  have hc := C.c'_pos h0 h1 hl
  have hle := mul_le_mul_of_nonneg_left (C.le_area hK hL h0 h1 hl) hc.le
  rw [Real.rpow_one]
  by_cases he : area K (C.a l) = area L (C.b l)
  · refine ⟨le_trans (le_of_eq ?_) hle, fun _ => he⟩
    simp only [c', ← he]
    rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul, Real.sq_sqrt hA.le]
    field_simp
  · have h2 := mul_lt_mul_of_pos_left (section_volume_lt hA hB he h0 h1) hV
    have h3 : V < C.c' l * area (mix t K L) (C.c l) := by
      refine lt_of_lt_of_le ?_ hle
      simp only [c']; linarith
    exact ⟨h3.le, fun h => absurd h h3.ne⟩

end Coupling

/-- Volume in one direction: no gain of volume forces the profiles to be translates. -/
theorem profile_translate (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {V : ℝ}
    (e1 : volume.real K = V) (e2 : volume.real L = V) (hM : volume.real (mix t K L) ≤ V) :
    ∃ κ lo hi, Prod.fst '' K = Icc lo hi ∧ Prod.fst '' L = Icc (lo + κ) (hi + κ) ∧
      ∀ r ∈ Ioo lo hi, area L (r + κ) = area K r := by
  obtain ⟨C⟩ := exists_coupling hK hL t e1 e2
  have hMc := isCompact_mix (t := t) hK.compact hL.compact
  have hM1 : moment 1 (mix t K L) ≤ ENNReal.ofReal V := by
    have : moment 1 (mix t K L) = volume (mix t K L) := by
      simp only [moment, Real.rpow_one]; exact lintegral_area hMc
    rw [this, ← ENNReal.ofReal_toReal hMc.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hM
  rw [C.moment_mix h0 h1 one_pos] at hM1
  have hc : ∫⁻ _l in Ioo (0:ℝ) 1, ENNReal.ofReal V = ENNReal.ofReal V := by simp
  have hae := ae_eq_of_ae_le_of_lintegral_le (μ := volume.restrict (Ioo (0:ℝ) 1))
    (f := fun _ => ENNReal.ofReal V)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun l hl =>
      ENNReal.ofReal_le_ofReal (C.volume_step hK.compact hL.compact h0 h1 hl).1))
    (by rw [hc]; exact ENNReal.ofReal_ne_top) (C.aemeas hK.compact hL.compact 1)
    (by rw [hc]; exact hM1)
  have hall := C.areas_eq (by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with l hl hl'
    have hs := C.volume_step hK.compact hL.compact h0 h1 hl'
    exact hs.2 ((ENNReal.ofReal_eq_ofReal_iff C.hV.le (C.hV.le.trans hs.1)).1 hl))
  obtain ⟨κ, k1, k2, k3⟩ := C.translate hall
  exact ⟨κ, C.lo, C.hi, C.hK, by rw [C.hL, k1, k2], k3⟩

/-- The equal volume midpoint inequality in one direction for `0 < q ≤ 5/2`, with its strict
form when the volume of the midpoint body is larger. -/
theorem moment_mid (hK : Body K) (hL : Body L) {V q : ℝ} (hq : 0 < q) (hq' : q ≤ 5 / 2)
    (e1 : volume.real K = V) (e2 : volume.real L = V) :
    (moment q K + moment q L) / 2 ≤ moment q (mix (1/2) K L) ∧
    (V < volume.real (mix (1/2) K L) → moment q K ≠ ∞ → moment q L ≠ ∞ →
      (moment q K + moment q L) / 2 < moment q (mix (1/2) K L)) := by
  obtain ⟨C⟩ := exists_coupling hK hL (1/2) e1 e2
  have h0 : (0:ℝ) < 1/2 := by norm_num
  have h1 : (1/2:ℝ) < 1 := by norm_num
  have hMc := isCompact_mix (t := 1/2) hK.compact hL.compact
  set f : ℝ → ℝ := fun l => V * ((area K (C.a l) ^ q * (area K (C.a l))⁻¹
    + area L (C.b l) ^ q * (area L (C.b l))⁻¹) / 2) with hf
  have hV := C.hV
  have hsum : (moment q K + moment q L) / 2 = ∫⁻ l in Ioo (0:ℝ) 1, ENNReal.ofReal (f l) := by
    have mK : AEMeasurable (fun l => ENNReal.ofReal (V * (area K (C.a l) ^ q * (area K (C.a l))⁻¹)))
        (volume.restrict (Ioo (0:ℝ) 1)) := by
      have := C.ca.aemeasurable (μ := volume) measurableSet_Ioo
      exact (((this.pow_const q).mul this.inv).const_mul V).ennreal_ofReal
    rw [C.moment_left hq, C.moment_right hq, ← lintegral_add_left' mK, div_eq_mul_inv,
      ← lintegral_mul_const' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun l hl => ?_
    have := C.pa l hl; have := C.pb l hl
    simp only [hf]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
        rw [ENNReal.ofReal_inv_of_pos two_pos]; simp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hstep : ∀ l ∈ Ioo (0:ℝ) 1, 0 ≤ f l ∧
      f l ≤ C.c' l * area (mix (1/2) K L) (C.c l) ^ q ∧
      (f l = C.c' l * area (mix (1/2) K L) (C.c l) ^ q →
        V = C.c' l * area (mix (1/2) K L) (C.c l) ^ (1:ℝ)) := by
    intro l hl
    have hA := C.pa l hl
    have hB := C.pb l hl
    have hc := C.c'_pos h0 h1 hl
    have hle := C.le_area hK.compact hL.compact h0 h1 hl
    have e3 : (1 - 1/2 : ℝ) * √(area K (C.a l)) + 1/2 * √(area L (C.b l))
        = (√(area K (C.a l)) + √(area L (C.b l))) / 2 := by ring
    rw [e3] at hle
    have hsq : 0 < ((√(area K (C.a l)) + √(area L (C.b l))) / 2) ^ 2 := by
      have := Real.sqrt_pos.2 hA; have := Real.sqrt_pos.2 hB; positivity
    have hle2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsq.le hle hq.le) hc.le
    refine ⟨by simp only [hf]; positivity, ?_⟩
    by_cases he : area K (C.a l) = area L (C.b l)
    · have hc1 : C.c' l = V * (area K (C.a l))⁻¹ := by
        simp only [Coupling.c', ← he]; ring
      have hf1 : f l = C.c' l * area K (C.a l) ^ q := by
        simp only [hf, hc1, ← he]; ring
      have hs1 : ((√(area K (C.a l)) + √(area L (C.b l))) / 2) ^ 2 = area K (C.a l) := by
        rw [← he, add_self_div_two, Real.sq_sqrt hA.le]
      rw [hs1] at hle2 hle
      refine ⟨hf1 ▸ hle2, fun h => ?_⟩
      rw [hf1] at h
      have h3 := mul_left_cancel₀ hc.ne' h
      have h4 : area K (C.a l) = area (mix (1/2) K L) (C.c l) :=
        Real.rpow_left_injOn hq.ne' hA.le (area_nonneg _ _) h3
      rw [Real.rpow_one, ← h4, hc1]; field_simp
    · have h2 := mul_lt_mul_of_pos_left (section_power_lt hA hB he hq hq') hV
      have h3 : f l < C.c' l * area (mix (1/2) K L) (C.c l) ^ q := by
        refine lt_of_lt_of_le ?_ hle2
        simp only [hf, Coupling.c']
        refine h2.trans_le (le_of_eq ?_); ring
      exact ⟨h3.le, fun h => absurd h h3.ne⟩
  have hmono : (moment q K + moment q L) / 2 ≤ moment q (mix (1/2) K L) := by
    rw [hsum, C.moment_mix h0 h1 hq]
    exact setLIntegral_mono' measurableSet_Ioo fun l hl =>
      ENNReal.ofReal_le_ofReal (hstep l hl).2.1
  refine ⟨hmono, fun hgt fK fL => lt_of_le_of_ne hmono fun heq => ?_⟩
  have hfin : (moment q K + moment q L) / 2 ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.2 ⟨fK, fL⟩) two_ne_zero
  have hge := heq.ge
  rw [hsum] at hfin
  rw [hsum, C.moment_mix h0 h1 hq] at hge
  have hae := ae_eq_of_ae_le_of_lintegral_le (μ := volume.restrict (Ioo (0:ℝ) 1))
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun l hl =>
      ENNReal.ofReal_le_ofReal (hstep l hl).2.1)) hfin (C.aemeas hK.compact hL.compact q) hge
  have hvol : moment 1 (mix (1/2) K L) = ENNReal.ofReal V := by
    rw [C.moment_mix h0 h1 one_pos]
    have : ∫⁻ _l in Ioo (0:ℝ) 1, ENNReal.ofReal V = ENNReal.ofReal V := by simp
    rw [← this]
    refine lintegral_congr_ae ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with l hl hl'
    obtain ⟨s1, s2, s3⟩ := hstep l hl'
    rw [← s3 ((ENNReal.ofReal_eq_ofReal_iff s1 (s1.trans s2)).1 hl)]
  have : volume.real (mix (1/2) K L) = V := by
    have h5 : moment 1 (mix (1/2) K L) = volume (mix (1/2) K L) := by
      simp only [moment, Real.rpow_one]; exact lintegral_area hMc
    rw [Measure.real, ← h5, hvol, ENNReal.toReal_ofReal hV.le]
  exact hgt.ne' this

end PlaneSections
end

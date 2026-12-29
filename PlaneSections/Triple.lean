module

public import Mathlib
public import PlaneSections.BM
public import PlaneSections.Slice
public import PlaneSections.Pencil
public import PlaneSections.Layer

@[expose] public section

/-!
# The equal volume inequality for collinear triples

For a body `K ⊂ ℝ² × ℝ` let `len K a` be the length of the fibre over `a`. The integral
`∫∫ f(a) f(b) f((1-s)a + sb)` with `f = len K` is `∫∫_{K × K} f((1-s)πx + sπy) dx dy`, and its
superlevel sets in `K × K` mix by the Brunn-Minkowski inequality in dimension six.
-/

open MeasureTheory Set Module Topology
open scoped Pointwise ENNReal

namespace PlaneSections

/-- The ambient space, written as plane times line. -/
abbrev PL := (ℝ × ℝ) × ℝ

instance : (volume : Measure PL).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance
instance : (volume : Measure (PL × PL)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

variable {K L : Set PL} {s t : ℝ}

/-- The fibre of `K` over a point of the plane. -/
def fibre (K : Set PL) (a : ℝ × ℝ) : Set ℝ := {z | (a, z) ∈ K}

/-- Fibre length in `[0, ∞]`. -/
noncomputable def fib (K : Set PL) (a : ℝ × ℝ) : ℝ≥0∞ := volume (fibre K a)

/-- Fibre length. -/
noncomputable def len (K : Set PL) (a : ℝ × ℝ) : ℝ := volume.real (fibre K a)

theorem isCompact_fibre (hK : IsCompact K) (a : ℝ × ℝ) : IsCompact (fibre K a) := by
  refine (hK.image continuous_snd).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop : Continuous fun z : ℝ => (a, z))) ?_
  exact fun z hz => ⟨(a, z), hz, rfl⟩

theorem ofReal_len (hK : IsCompact K) (a : ℝ × ℝ) : ENNReal.ofReal (len K a) = fib K a :=
  ENNReal.ofReal_toReal (isCompact_fibre hK a).measure_lt_top.ne

theorem measurable_fib (hK : MeasurableSet K) : Measurable (fib K) :=
  measurable_measure_prodMk_left hK

theorem measurable_len (hK : MeasurableSet K) : Measurable (len K) :=
  (measurable_fib hK).ennreal_toReal

theorem convex_fibre (hK : Convex ℝ K) (a : ℝ × ℝ) : Convex ℝ (fibre K a) := by
  intro x hx y hy u v hu hv huv
  have := hK hx hy hu hv huv
  have e : u • (a, x) + v • (a, y) = (a, u • x + v • y) := by
    refine Prod.ext ?_ rfl
    change u • a + v • a = a
    rw [← add_smul, huv, one_smul]
  rw [e] at this; exact this

/-- A nonempty fibre has length at least `r ≥ 0` iff it contains two points at that distance. -/
theorem le_len_iff (hK : Body K) {a : ℝ × ℝ} (hne : (fibre K a).Nonempty) {r : ℝ} :
    r ≤ len K a ↔ ∃ w₁ ∈ fibre K a, ∃ w₂ ∈ fibre K a, r ≤ w₂ - w₁ := by
  have hc := isCompact_fibre hK.compact a
  have hv := convex_fibre hK.convex a
  constructor
  · intro h
    refine ⟨_, hc.sInf_mem hne, _, hc.sSup_mem hne, h.trans ?_⟩
    have e := eq_Icc_of_connected_compact ⟨hne, hv.isPreconnected⟩ hc
    have hle : sInf (fibre K a) ≤ sSup (fibre K a) := csInf_le_csSup hne hc.bddBelow hc.bddAbove
    rw [len, e]
    simp only [Real.volume_real_Icc]
    rw [← e]
    exact max_le le_rfl (sub_nonneg.2 hle)
  · rintro ⟨w₁, h₁, w₂, h₂, h⟩
    refine h.trans ?_
    rcases le_total w₁ w₂ with hw | hw
    · have : volume.real (Icc w₁ w₂) ≤ len K a :=
        measureReal_mono (hv.ordConnected.out h₁ h₂) hc.measure_lt_top.ne
      rwa [Real.volume_real_Icc_of_le hw] at this
    · exact (sub_nonpos.2 hw).trans measureReal_nonneg

/-- The projection to the plane of the point dividing `xy` in the ratio `s`. -/
def proj (s : ℝ) (p : PL × PL) : ℝ × ℝ := (1 - s) • p.1.1 + s • p.2.1

theorem continuous_proj (s : ℝ) : Continuous (proj s) := by unfold proj; fun_prop

/-- Pairs of points of `K` for which the fibre at the dividing point has length at least `r`. -/
def heights (K : Set PL) (s r : ℝ) : Set (PL × PL) := {p | p ∈ K ×ˢ K ∧ r ≤ len K (proj s p)}

/-- The six-dimensional volume of `heights`. -/
noncomputable def hvol (K : Set PL) (s r : ℝ) : ℝ := volume.real (heights K s r)

theorem fibre_proj_nonempty (hK : Convex ℝ K) (h0 : 0 ≤ s) (h1 : s ≤ 1) {p : PL × PL}
    (hp : p ∈ K ×ˢ K) : (fibre K (proj s p)).Nonempty :=
  ⟨(1 - s) • p.1.2 + s • p.2.2, hK hp.1 hp.2 (sub_nonneg.2 h1) h0 (by ring)⟩

theorem heights_subset (K : Set PL) (s r : ℝ) : heights K s r ⊆ K ×ˢ K := fun _ h => h.1

theorem mem_heights_iff (hK : Body K) (h0 : 0 ≤ s) (h1 : s ≤ 1) {r : ℝ} {p : PL × PL} :
    p ∈ heights K s r ↔ p ∈ K ×ˢ K ∧
      ∃ w₁, (proj s p, w₁) ∈ K ∧ ∃ w₂, (proj s p, w₂) ∈ K ∧ r ≤ w₂ - w₁ := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, (le_len_iff hK (fibre_proj_nonempty hK.convex h0 h1 hp)).1 h⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, (le_len_iff hK (fibre_proj_nonempty hK.convex h0 h1 hp)).2 h⟩

theorem isCompact_heights (hK : Body K) (h0 : 0 ≤ s) (h1 : s ≤ 1) (r : ℝ) :
    IsCompact (heights K s r) := by
  set I := Prod.snd '' K
  have hI : IsCompact I := hK.compact.image continuous_snd
  set D : Set ((PL × PL) × (ℝ × ℝ)) := {q | q ∈ (K ×ˢ K) ×ˢ (I ×ˢ I) ∧
    (proj s q.1, q.2.1) ∈ K ∧ (proj s q.1, q.2.2) ∈ K ∧ r ≤ q.2.2 - q.2.1}
  have cp := continuous_proj s
  have hD : IsCompact D := by
    refine ((hK.compact.prod hK.compact).prod (hI.prod hI)).of_isClosed_subset ?_ fun _ h => h.1
    refine ((hK.compact.prod hK.compact).prod (hI.prod hI)).isClosed.inter
      (IsClosed.inter (hK.compact.isClosed.preimage (f := fun q : (PL × PL) × (ℝ × ℝ) =>
          (proj s q.1, q.2.1)) (by fun_prop))
      (IsClosed.inter (hK.compact.isClosed.preimage (f := fun q : (PL × PL) × (ℝ × ℝ) =>
          (proj s q.1, q.2.2)) (by fun_prop)) (isClosed_le (f := fun _ : (PL × PL) × (ℝ × ℝ) => r)
        (g := fun q => q.2.2 - q.2.1) (by fun_prop) (by fun_prop))))
  convert hD.image continuous_fst using 1
  ext p
  rw [mem_heights_iff hK h0 h1]
  constructor
  · rintro ⟨hp, w₁, h₁, w₂, h₂, h⟩
    exact ⟨(p, (w₁, w₂)), ⟨⟨hp, ⟨_, h₁, rfl⟩, ⟨_, h₂, rfl⟩⟩, h₁, h₂, h⟩, rfl⟩
  · rintro ⟨⟨p, w₁, w₂⟩, ⟨⟨hp, -⟩, h₁, h₂, h⟩, rfl⟩
    exact ⟨hp, w₁, h₁, w₂, h₂, h⟩

/-- Height sets mix. -/
theorem heights_mix (hK : Body K) (hL : Body L) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (r u : ℝ) :
    mix t (heights K s r) (heights L s u) ⊆ heights (mix t K L) s ((1 - t) * r + t * u) := by
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_mix_iff.1 hp
  obtain ⟨hx, w₁, h₁, w₂, h₂, h⟩ := (mem_heights_iff hK h0 h1).1 hx
  obtain ⟨hy, v₁, g₁, v₂, g₂, g⟩ := (mem_heights_iff hL h0 h1).1 hy
  rw [mem_heights_iff (hK.mix hL t0 t1) h0 h1]
  have e : proj s ((1 - t) • x + t • y) = (1 - t) • proj s x + t • proj s y := by
    simp only [proj, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]; module
  refine ⟨⟨mem_mix hx.1 hy.1, mem_mix hx.2 hy.2⟩, (1 - t) • w₁ + t • v₁, ?_,
    (1 - t) • w₂ + t • v₂, ?_, ?_⟩
  · rw [e]; exact mem_mix h₁ g₁
  · rw [e]; exact mem_mix h₂ g₂
  · have a1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 t1)
    have a2 := mul_le_mul_of_nonneg_left g t0
    simp only [smul_eq_mul]; linarith

theorem heights_zero (K : Set PL) (s : ℝ) : heights K s 0 = K ×ˢ K := by
  ext p; exact ⟨fun h => h.1, fun h => ⟨h, measureReal_nonneg⟩⟩

theorem hvol_zero (K : Set PL) (s : ℝ) : hvol K s 0 = volume.real K ^ 2 := by
  rw [hvol, heights_zero, Measure.volume_eq_prod, measureReal_prod_prod, sq]

theorem measure_heights_ne_top (hK : IsCompact K) (s r : ℝ) : volume (heights K s r) ≠ ∞ :=
  ((measure_mono (heights_subset K s r)).trans_lt (hK.prod hK).measure_lt_top).ne

theorem layered_hvol (hK : IsCompact K) (s : ℝ) : Layered (hvol K s) where
  anti := by
    intro r _ u _ hru
    exact measureReal_mono (fun p hp => ⟨hp.1, hru.trans hp.2⟩) (measure_heights_ne_top hK s r)
  nonneg _ := measureReal_nonneg
  bdd := by
    refine ⟨volume.real (Prod.snd '' K), measureReal_nonneg, fun r hr => ?_⟩
    have : heights K s r = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨-, h⟩
      have : len K (proj s p) ≤ volume.real (Prod.snd '' K) :=
        measureReal_mono (fun z hz => ⟨(proj s p, z), hz, rfl⟩)
          (hK.image continuous_snd).measure_lt_top.ne
      linarith
    rw [hvol, this, measureReal_empty]

theorem lintegral_fib (hK : MeasurableSet K) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, fib K a * g a = ∫⁻ x in K, g x.1 := by
  rw [← lintegral_indicator hK, Measure.volume_eq_prod (ℝ × ℝ) ℝ,
    lintegral_prod (K.indicator fun x : PL => g x.1)
      (Measurable.indicator (hg.comp measurable_fst) hK).aemeasurable]
  refine lintegral_congr fun a => ?_
  have : ∀ z : ℝ, K.indicator (fun x : PL => g x.1) (a, z)
      = (fibre K a).indicator (fun _ => g a) z := by
    intro z; by_cases h : (a, z) ∈ K
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ fibre K a from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ fibre K a from h)]
  simp only [this]
  have hmf : MeasurableSet (fibre K a) := measurable_prodMk_left hK
  rw [lintegral_indicator hmf, setLIntegral_const, mul_comm]
  rfl

theorem triple_eq (hK : IsCompact K) (s : ℝ) :
    triple (fib K) s = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (hvol K s r) := by
  have hKm := hK.measurableSet
  have hf := measurable_fib hKm
  have hF : Measurable fun p : PL × PL => fib K (proj s p) := hf.comp (continuous_proj s).measurable
  have h1 : triple (fib K) s = ∫⁻ p in K ×ˢ K, fib K (proj s p) := by
    rw [Measure.volume_eq_prod PL PL, ← Measure.prod_restrict, lintegral_prod _ hF.aemeasurable]
    have h2 : ∀ x : PL, ∫⁻ y in K, fib K (proj s (x, y))
        = ∫⁻ b, fib K b * fib K ((1 - s) • x.1 + s • b) := fun x =>
      (lintegral_fib hKm (g := fun b => fib K ((1 - s) • x.1 + s • b))
        (hf.comp (by fun_prop))).symm
    simp only [h2]
    rw [← lintegral_fib hKm (g := fun a => ∫⁻ b, fib K b * fib K ((1 - s) • a + s • b))
      (Measurable.lintegral_prod_right'
        (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => fib K q.2 * fib K ((1 - s) • q.1 + s • q.2))
        ((hf.comp measurable_snd).mul (hf.comp (by fun_prop))))]
    refine lintegral_congr fun a => ?_
    rw [← lintegral_const_mul _ (by exact hf.mul (hf.comp (by fun_prop)))]
    refine lintegral_congr fun b => ?_
    rw [mul_assoc]
  rw [h1]
  simp only [← ofReal_len hK]
  have hm : Measurable fun p : PL × PL => len K (proj s p) :=
    (measurable_len hKm).comp (continuous_proj s).measurable
  rw [lintegral_eq_lintegral_meas_le (f := fun p : PL × PL => len K (proj s p)) _
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    hm.aemeasurable]
  refine lintegral_congr fun r => ?_
  rw [Measure.restrict_apply' (hKm.prod hKm), hvol, Measure.real,
    ENNReal.ofReal_toReal (measure_heights_ne_top hK s r)]
  congr 1
  ext p; exact and_comm

/-- Large bodies have large height sets at some positive height. -/
theorem exists_height (hK : Body K) (h0 : 0 ≤ s) (h1 : s ≤ 1) {V : ℝ} (hV : 0 ≤ V)
    (h : V < volume.real K) : ∃ r > 0, V ^ 2 < hvol K s r := by
  set A : ℕ → Set (PL × PL) := fun n => heights K s (1 / ((n:ℝ) + 1))
  have hA : Monotone A := by
    intro m n hmn p hp
    refine ⟨hp.1, le_trans ?_ hp.2⟩
    have : (m:ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hsub : interior K ×ˢ interior K ⊆ ⋃ n, A n := by
    rintro p ⟨h₁, h₂⟩
    have hc : (1 - s) • p.1 + s • p.2 ∈ interior K :=
      hK.convex.interior h₁ h₂ (sub_nonneg.2 h1) h0 (by ring)
    set c := (1 - s) • p.1 + s • p.2 with hcdef
    have hn : fibre K c.1 ∈ 𝓝 c.2 :=
      (by fun_prop : Continuous fun z : ℝ => (c.1, z)).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hc)
    have hpos : 0 < len K (proj s p) := by
      have : proj s p = c.1 := by simp [hcdef, proj]
      rw [this]
      exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume hn).ne'
        (isCompact_fibre hK.compact _).measure_lt_top.ne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact mem_iUnion.2 ⟨n, ⟨interior_subset h₁, interior_subset h₂⟩, hn.le⟩
  have hvK : volume (interior K) = volume K :=
    measure_interior_of_null_frontier (hK.convex.addHaar_frontier volume)
  have hlt : ENNReal.ofReal (V ^ 2) < ⨆ n, volume (A n) := by
    rw [← hA.measure_iUnion]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, hvK, ← sq, ENNReal.ofReal_pow hV]
    have : ENNReal.ofReal V < volume K :=
      (ENNReal.ofReal_lt_iff_lt_toReal hV hK.compact.measure_lt_top.ne).2 h
    gcongr
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt
  exact ⟨1 / ((n:ℝ) + 1), by positivity,
    (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg V) (measure_heights_ne_top hK.compact _ _)).1 hn⟩

/-- **Equal volume inequality for collinear triples.** -/
theorem triple_mid (hK : Body K) (hL : Body L) (hV : volume.real K = volume.real L)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (triple (fib K) s + triple (fib L) s) / 2 ≤ triple (fib (mix (1/2) K L)) s ∧
    (volume.real K < volume.real (mix (1/2) K L) →
      (triple (fib K) s + triple (fib L) s) / 2 < triple (fib (mix (1/2) K L)) s) := by
  have hM := hK.mix hL (t := 1/2) (by norm_num) (by norm_num)
  rw [triple_eq hK.compact, triple_eq hL.compact, triple_eq hM.compact]
  have key := layer_mix (layered_hvol hK.compact s) (layered_hvol hL.compact s)
    (layered_hvol hM.compact s) (hvol_zero K s) ((hvol_zero L s).trans (by rw [hV])) ?_
  · exact ⟨key.1, fun h => key.2 (exists_height hM h0 h1 measureReal_nonneg h)⟩
  · intro z r u hz _ _ hr hu
    have ne : ∀ {X : Set PL} {r : ℝ}, z < hvol X s r → (heights X s r).Nonempty := by
      intro X r h
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      rw [hvol, he, measureReal_empty] at h
      linarith
    have h2 := bm_min (volume : Measure (PL × PL)) finrank_pos (isCompact_heights hK h0 h1 r)
      (isCompact_heights hL h0 h1 u) (ne hr) (ne hu) (t := 1/2) (by norm_num) (by norm_num) hz hr hu
    refine h2.trans_le (measureReal_mono ?_ (measure_heights_ne_top hM.compact _ _))
    have h3 := heights_mix hK hL h0 h1 (t := 1/2) (by norm_num) (by norm_num) r u
    rwa [show (1 - 1/2 : ℝ) * r = 1/2 * r by ring] at h3

theorem triple_ne_top (hK : IsCompact K) (s : ℝ) : triple (fib K) s ≠ ∞ := by
  rw [triple_eq hK]; exact (layered_hvol hK s).lintegral_ne_top

end PlaneSections
end

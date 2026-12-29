module

public import Mathlib
public import PlaneSections.BM

@[expose] public section

/-!
# Parallel sections of a convex body in `ℝ × (ℝ × ℝ)`
-/

open MeasureTheory Set Module Topology
open scoped Pointwise ENNReal

namespace PlaneSections

/-- A compact convex set with nonempty interior. -/
structure Body {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Set V) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  int : (interior K).Nonempty

namespace Body
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : Set V}

theorem nonempty (hK : Body K) : K.Nonempty := hK.int.mono interior_subset

theorem smul (hK : Body K) {s : ℝ} (hs : 0 < s) : Body (s • K) where
  convex := hK.convex.smul s
  compact := hK.compact.smul s
  int := by rw [interior_smul₀ hs.ne']; exact hK.int.smul_set

theorem mix (hK : Body K) (hL : Body L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Body (mix t K L) where
  convex := (hK.convex.smul _).add (hL.convex.smul _)
  compact := isCompact_mix hK.compact hL.compact
  int := by
    rcases h0.eq_or_lt with rfl | h0
    · obtain ⟨y, hy⟩ := hL.nonempty
      have : PlaneSections.mix 0 K L = K := by
        ext z; rw [mem_mix_iff]; constructor
        · rintro ⟨x, hx, y, hy, rfl⟩; simpa using hx
        · intro hz; exact ⟨z, hz, y, hy, by simp⟩
      rw [this]; exact hK.int
    · have h2 := (hL.smul h0).int
      have h3 : ((1 - t) • K + interior (t • L)).Nonempty := hK.nonempty.smul_set.add h2
      refine h3.mono (interior_maximal ?_ (isOpen_interior.add_left))
      exact add_subset_add_left interior_subset

theorem measure_pos [MeasurableSpace V] (hK : Body K) (μ : Measure V) [μ.IsOpenPosMeasure] :
    0 < μ K := (isOpen_interior.measure_pos μ hK.int).trans_le (measure_mono interior_subset)

theorem real_pos [MeasurableSpace V] (hK : Body K) (μ : Measure V) [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] : 0 < μ.real K :=
  ENNReal.toReal_pos (hK.measure_pos μ).ne' hK.compact.measure_lt_top.ne

/-- Bodies pass through linear isomorphisms. -/
theorem preimage {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hK : Body K)
    (e : W ≃L[ℝ] V) : Body (e ⁻¹' K) where
  convex := hK.convex.linear_preimage e.toLinearEquiv.toLinearMap
  compact := e.toHomeomorph.isCompact_preimage.2 hK.compact
  int := by
    have : interior (e ⁻¹' K) = e ⁻¹' interior K := (e.toHomeomorph.preimage_interior K).symm
    rw [this]; exact hK.int.preimage e.surjective

end Body

theorem mix_preimage {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : W ≃L[ℝ] V) (t : ℝ) (K L : Set V) :
    e ⁻¹' mix t K L = mix t (e ⁻¹' K) (e ⁻¹' L) := by
  ext z
  simp only [mem_preimage, mem_mix_iff]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨e.symm x, by simpa, e.symm y, by simpa, ?_⟩
    apply e.injective; simp [h]
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨e x, hx, e y, hy, by simp⟩

/-- The section over `r` of the first coordinate. -/
def slice (K : Set (ℝ × (ℝ × ℝ))) (r : ℝ) : Set (ℝ × ℝ) := {p | (r, p) ∈ K}

/-- Its area. -/
noncomputable def area (K : Set (ℝ × (ℝ × ℝ))) (r : ℝ) : ℝ := volume.real (slice K r)

variable {K L : Set (ℝ × (ℝ × ℝ))}

theorem isCompact_slice (hK : IsCompact K) (r : ℝ) : IsCompact (slice K r) := by
  have : slice K r = Prod.snd '' (K ∩ Prod.fst ⁻¹' {r}) := by
    ext p; constructor
    · intro hp; exact ⟨(r, p), ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨⟨r', p'⟩, ⟨h, h'⟩, rfl⟩; obtain rfl : r' = r := h'; exact h
  rw [this]
  exact (hK.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd

theorem area_nonneg (K : Set (ℝ × (ℝ × ℝ))) (r : ℝ) : 0 ≤ area K r := measureReal_nonneg

theorem slice_nonempty {r : ℝ} : (slice K r).Nonempty ↔ r ∈ Prod.fst '' K := by
  constructor
  · rintro ⟨p, hp⟩; exact ⟨(r, p), hp, rfl⟩
  · rintro ⟨⟨r', p⟩, hp, rfl⟩; exact ⟨p, hp⟩

theorem area_eq_zero {r : ℝ} (h : r ∉ Prod.fst '' K) : area K r = 0 := by
  rw [area, not_nonempty_iff_eq_empty.1 (fun h' => h (slice_nonempty.1 h'))]; simp

theorem measurable_area (hK : IsCompact K) : Measurable (area K) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure (ℝ × ℝ))) hK.measurableSet).ennreal_toReal

theorem ofReal_area (hK : IsCompact K) (r : ℝ) :
    ENNReal.ofReal (area K r) = volume (slice K r) :=
  ENNReal.ofReal_toReal (isCompact_slice hK r).measure_lt_top.ne

theorem lintegral_area (hK : IsCompact K) :
    ∫⁻ r, ENNReal.ofReal (area K r) = volume K := by
  simp only [ofReal_area hK]
  exact (Measure.prod_apply hK.measurableSet).symm

theorem area_mix (hK : IsCompact K) (hL : IsCompact L) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    {x y : ℝ} (hx : x ∈ Prod.fst '' K) (hy : y ∈ Prod.fst '' L) :
    ((1 - t) * √(area K x) + t * √(area L y)) ^ 2 ≤ area (mix t K L) ((1 - t) * x + t * y) := by
  have h := bm_real (volume : Measure (ℝ × ℝ)) (d := 1) (by simp) (isCompact_slice hK x)
    (isCompact_slice hL y) (slice_nonempty.2 hx) (slice_nonempty.2 hy) h0 h1
  have e : (((1:ℕ):ℝ) + 1)⁻¹ = 1 / 2 := by norm_num
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  refine h.trans (measureReal_mono ?_ (isCompact_slice (isCompact_mix hK hL) _).measure_lt_top.ne)
  intro p hp
  obtain ⟨u, hu, w, hw, rfl⟩ := mem_mix_iff.1 hp
  exact (mem_mix (t := t) (A := K) (B := L) hu hw :)

theorem mix_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    (hK : Convex ℝ K) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : mix t K K = K := by
  ext z; rw [mem_mix_iff]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact hK hx hy (by linarith) h0 (by ring)
  · intro hz; exact ⟨z, hz, z, hz, by rw [← add_smul]; simp⟩

/-- Everything about the area profile that the transport argument uses. -/
theorem Body.profile (hK : Body K) : ∃ lo hi : ℝ, lo < hi ∧ Prod.fst '' K = Icc lo hi ∧
    ContinuousOn (area K) (Ioo lo hi) ∧ (∀ r ∈ Ioo lo hi, 0 < area K r) ∧
    IntegrableOn (area K) (Icc lo hi) ∧ ∫ r in lo..hi, area K r = volume.real K := by
  have hc : IsCompact (Prod.fst '' K) := hK.compact.image continuous_fst
  have hv : Convex ℝ (Prod.fst '' K) := hK.convex.linear_image (LinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hne : (Prod.fst '' K).Nonempty := hK.nonempty.image _
  have hI : Prod.fst '' K = Icc (sInf (Prod.fst '' K)) (sSup (Prod.fst '' K)) :=
    eq_Icc_of_connected_compact ⟨hne, hv.isPreconnected⟩ hc
  set lo := sInf (Prod.fst '' K)
  set hi := sSup (Prod.fst '' K)
  have hconc : ConcaveOn ℝ (Icc lo hi) (fun r => √(area K r)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    rw [← hI] at hx hy
    have h := area_mix hK.compact hK.compact hb (by linarith) hx hy
    rw [mix_self hK.convex hb (by linarith)] at h
    have : 1 - b = a := by linarith
    rw [this] at h
    simp only [smul_eq_mul]
    exact Real.le_sqrt_of_sq_le h
  -- a point with positive area
  obtain ⟨⟨r0, p0⟩, hp0⟩ := hK.int
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1 (mem_interior_iff_mem_nhds.1 hp0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : ∀ r ∈ U, W ⊆ slice K r := fun r hr p hp => hUW ⟨hr, hp⟩
  have hposU : ∀ r ∈ U, 0 < area K r := fun r hr =>
    ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ (Filter.mem_of_superset hW (hsub r hr))).ne'
      (isCompact_slice hK.compact r).measure_lt_top.ne
  have hr0 : r0 ∈ U := mem_of_mem_nhds hU
  have hUI : ∀ r ∈ U, r ∈ Icc lo hi := fun r hr =>
    hI ▸ slice_nonempty.1 ⟨p0, hsub r hr (mem_of_mem_nhds hW)⟩
  have hlt : lo < hi := by
    have h1 : r0 + ε/2 ∈ U := hball (by simp [abs_of_pos hε, hε])
    have := (hUI _ hr0).1
    have := (hUI _ h1).2
    linarith
  have hpos : ∀ r ∈ Ioo lo hi, 0 < area K r := by
    intro r hr
    have key : 0 < √(area K r) := by
      have hr0' := hUI r0 hr0
      have hs0 : 0 < √(area K r0) := Real.sqrt_pos.2 (hposU r0 hr0)
      -- write r between r0 and an endpoint
      have gen : ∀ z ∈ Icc lo hi, ∀ a b : ℝ, 0 < a → 0 ≤ b → a + b = 1 → a * r0 + b * z = r →
          0 < √(area K r) := by
        intro z hz a b ha hb hab h
        have := hconc.2 hr0' hz ha.le hb hab
        simp only [smul_eq_mul] at this
        rw [h] at this
        have : 0 ≤ b * √(area K z) := by positivity
        have : 0 < a * √(area K r0) := by positivity
        linarith
      rcases le_total r r0 with h | h
      · have hd : 0 < r0 - lo := by linarith [hr.1]
        refine gen lo (left_mem_Icc.2 hlt.le) ((r - lo)/(r0 - lo)) ((r0 - r)/(r0 - lo)) ?_ ?_ ?_ ?_
        · exact div_pos (by linarith [hr.1]) hd
        · exact div_nonneg (by linarith) hd.le
        · field_simp; ring
        · field_simp; ring
      · have hd : 0 < hi - r0 := by linarith [hr.2]
        refine gen hi (right_mem_Icc.2 hlt.le) ((hi - r)/(hi - r0)) ((r - r0)/(hi - r0)) ?_ ?_ ?_ ?_
        · exact div_pos (by linarith [hr.2]) hd
        · exact div_nonneg (by linarith) hd.le
        · field_simp; ring
        · field_simp; ring
    exact Real.sqrt_pos.1 key
  have hcont : ContinuousOn (area K) (Ioo lo hi) := by
    have h1 : ContinuousOn (fun r => √(area K r)) (Ioo lo hi) :=
      (hconc.subset Ioo_subset_Icc_self (convex_Ioo _ _)).continuousOn isOpen_Ioo
    refine (h1.pow 2).congr ?_
    intro r _; exact (Real.sq_sqrt (area_nonneg K r)).symm
  have hint : Integrable (area K) := by
    refine ⟨(measurable_area hK.compact).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (area_nonneg K)),
      lintegral_area hK.compact]
    exact hK.compact.measure_lt_top
  refine ⟨lo, hi, hlt, hI, hcont, hpos, hint.integrableOn, ?_⟩
  rw [intervalIntegral.integral_of_le hlt.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (area_nonneg K))
      (measurable_area hK.compact).aestronglyMeasurable, lintegral_area hK.compact]; rfl
  · intro r hr; exact area_eq_zero (by rwa [hI])

end PlaneSections
end

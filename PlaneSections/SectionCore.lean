module
public import Std

/-!
# Interpolation of superlevel quantiles

An order-theoretic lemma on suprema of sets of admissible heights. It is used for the layers of the
third moment.
-/
@[expose] public section
namespace PlaneSections
open Std Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The two properties needed of the supremum of an admissible-height set. -/
def HeightCut (P : R → Prop) (a : R) : Prop :=
  (∀ x, P x → x ≤ a) ∧ (∀ x, x < a → ∃ y, P y ∧ x < y)

/-- Strict superlevel quantiles can be interpolated even at atoms. The
geometric input is stability of the admissible heights under mixing. -/
theorem quantile_mix {P Q W : R → Prop} {a b c u v : R}
    (ha : HeightCut P a) (hb : HeightCut Q b) (hc : HeightCut W c)
    (hu : 0 < u) (hv : 0 < v) (h : u + v = 1)
    (mix : ∀ x y, P x → Q y → W (u*x + v*y)) :
    u*a + v*b ≤ c := by
  apply Classical.byContradiction
  intro hbad
  let d := u*a + v*b - c
  have hd : 0 < d := by unfold d; grind
  obtain ⟨x, px, hx⟩ := ha.2 (a-d) (by grind)
  obtain ⟨y, qy, hy⟩ := hb.2 (b-d) (by grind)
  have hx' := OrderedRing.mul_pos hu (show 0 < x-(a-d) by grind)
  have hy' := OrderedRing.mul_pos hv (show 0 < y-(b-d) by grind)
  have bound := hc.1 _ (mix x y px qy)
  have e : u * (x-(a-d)) + v * (y-(b-d)) = (u*x+v*y)-c := by
    have ed : (u+v)*d = d := by rw [h]; grind
    unfold d at *
    grind
  grind

end PlaneSections
end

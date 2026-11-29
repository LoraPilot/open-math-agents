import DualComposition
import ExceptionalPoints

namespace IsogenyFiber
open WeierstrassCurve.Affine
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

/-- Coordinate change from the original model to the target of the two raw isogenies. -/
def scaleDoubleModel (a : K) (ha : a ≠ 0) : (curve a).Point → (curve (-4*(-4*a))).Point
  | .zero => 0
  | .some x y h => .some (4*x) (8*y) (by
      apply smooth _ (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) ha))
      apply (on_curve _ _ _).mpr
      linear_combination 64*(on_curve a x y).mp h.1)

theorem dual_composition_points (a : K) (ha : a ≠ 0) (P : (curve a).Point) :
    twoIsogeny (-4*a) (mul_ne_zero (by norm_num) ha) (twoIsogeny a ha P) =
      scaleDoubleModel a ha (P+P) := by
  cases P with
  | zero => change 0 = scaleDoubleModel a ha (0+0); rw [zero_add]; rfl
  | some x y h =>
    by_cases hy : y=0
    · subst y
      obtain ⟨h₁,h₂⟩ := dual_composition_exceptional a ha (.some x 0 h) (Or.inr ⟨x,h,rfl⟩)
      rw [h₁,h₂]; rfl
    have hx : x ≠ 0 := by
      intro hz
      exact hy (by simpa [hz] using (on_curve a x y).mp h.1)
    have hX : imageX a x ≠ 0 := by rw [square_of_image a x y hx h.1]; positivity
    have hn : y ≠ (curve a).negY x y := by
      simp only [curve,WeierstrassCurve.Affine.negY,zero_mul,sub_zero]
      intro e; apply hy; linear_combination e / 2
    have hs : (curve a).slope x x y y = (3*x^2+a)/(2*y) := by
      rw [slope_of_Y_ne rfl hn]
      simp [curve,WeierstrassCurve.Affine.negY,two_mul]
    obtain ⟨h₁,h₂⟩ := dual_composition_affine a x y hx hy h.1
    rw [Point.add_self_of_Y_ne hn]
    simp only [twoIsogeny,dif_neg hx,dif_neg hX,scaleDoubleModel,Point.some.injEq]
    rw [h₁,h₂,hs]
    constructor <;> simp [curve,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negY] <;> ring

end IsogenyFiber
#print axioms IsogenyFiber.dual_composition_points

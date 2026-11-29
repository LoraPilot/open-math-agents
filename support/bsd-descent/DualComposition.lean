import IsogenyFiber

namespace IsogenyFiber

/-- On the affine doubling chart, applying the two isogenies scales the tangent
doubling coordinates by 4 and 8. -/
theorem dual_composition_affine {K : Type*} [Field K] [CharZero K]
    (a x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (H : (curve a).Equation x y) :
    let m := (3*x^2+a)/(2*y)
    let d := m^2-2*x
    imageX (-4*a) (imageX a x) = 4*d ∧
    imageY (-4*a) (imageX a x) (imageY a x y) = 8*(m*(x-d)-y) := by
  dsimp only
  have eq := (on_curve a x y).mp H
  have hX := square_of_image a x y hx H
  have ha : a = (y^2-x^3)/x := by
    apply (eq_div_iff hx).mpr
    linear_combination -eq
  rw [hX,ha]
  unfold imageX imageY
  constructor <;> field_simp [hx,hy] <;> ring

end IsogenyFiber
#print axioms IsogenyFiber.dual_composition_affine

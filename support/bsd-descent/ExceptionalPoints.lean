import TwoIsogeny

namespace IsogenyFiber
open WeierstrassCurve.Affine
open scoped Classical

/-- At infinity and at every affine point with zero ordinate both successive
isogenies and the tangent-group doubling land at infinity. -/
theorem dual_composition_exceptional {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : a ≠ 0) (P : (curve a).Point)
    (exceptional : P = 0 ∨ ∃ x h, P = .some x 0 h) :
    twoIsogeny (-4*a) (mul_ne_zero (by norm_num) ha) (twoIsogeny a ha P) = 0 ∧
      P + P = 0 := by
  rcases exceptional with rfl | ⟨x,h,rfl⟩
  · exact ⟨rfl,zero_add _⟩
  constructor
  · by_cases hx : x = 0
    · subst x; simp [twoIsogeny]
    · have e : imageX a x = 0 := by simpa using square_of_image a x 0 hx h.1
      simp [twoIsogeny,hx,e]
  · apply Point.add_self_of_Y_eq
    simp [curve,WeierstrassCurve.Affine.negY]

end IsogenyFiber
#print axioms IsogenyFiber.dual_composition_exceptional

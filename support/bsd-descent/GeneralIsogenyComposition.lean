import GeneralIsogenyFiber

namespace DyadicDescent

/-- After rescaling by (4,8), applying the isogeny formula twice gives the
tangent doubling coordinates on the complement of the two-torsion. -/
theorem general_two_isogeny_composition {K : Type*} [Field K] [CharZero K]
    (a b x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : y^2 = x^3+a*x^2+b*x) :
    let X := (y/x)^2
    let Y := y*(1-b/x^2)
    let slope := (3*x^2+2*a*x+b)/(2*y)
    let xd := slope^2-a-2*x
    (Y/X)^2/4 = xd ∧ Y*(1-(a^2-4*b)/X^2)/8 = slope*(x-xd)-y := by
  dsimp
  constructor <;> field_simp [hx,hy] <;> grind

end DyadicDescent
#print axioms DyadicDescent.general_two_isogeny_composition

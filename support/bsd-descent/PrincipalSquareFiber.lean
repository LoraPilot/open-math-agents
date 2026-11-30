import Mathlib.Algebra.Group.Subgroup.Ker

namespace DyadicDescent

/-- In the same ideal class, labels of two square principal ideals differ by a square
times an element generating the unit ideal. -/
theorem principal_square_fiber {A B : Type*} [CommGroup A] [CommGroup B]
    (p : A →* B) {a b t : A} {I J : B} (ha : p a = I ^ 2) (hb : p b = J ^ 2)
    (ht : I / J = p t) : ∃ u ∈ p.ker, a / b = u * t ^ 2 := by
  refine ⟨(a / b) / t ^ 2, ?_, (div_mul_cancel _ _).symm⟩
  change p ((a / b) / t ^ 2) = 1
  rw [map_div, map_div, map_pow, ha, hb, ← ht, div_pow, div_self']

end DyadicDescent

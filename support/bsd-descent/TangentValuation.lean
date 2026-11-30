import QuarticTangents
import Mathlib.RingTheory.Valuation.Basic

namespace DyadicDescent

/-- At a place where the opposite tangent and 4b are units, the twist has square valuation. -/
theorem square_valuation_of_opposite_tangent_unit {F Γ : Type*}
    [Field F] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation F Γ)
    (b r x y z X Y Z c s : F)
    (base : x^2=4*b*y^2+r*z^2) (pt : X^2=4*b*Y^2+r*Z^2)
    (ev : conicPolar b r x y z X Y Z=c*s^2) (ns : s ≠ 0)
    (unitB : ν (4*b)=1) (unitOpp : ν (conicPolar b r x y (-z) X Y Z)=1) :
    IsSquare (ν c) := by
  have prod : conicPolar b r x y z X Y Z * conicPolar b r x y (-z) X Y Z =
      (4*b)*(y*X-x*Y)^2 := by
    unfold conicPolar
    linear_combination (X^2-4*b*Y^2)*base + r*z^2*pt
  rw [ev] at prod
  have val := congrArg ν prod
  simp only [map_mul, map_pow] at val
  rw [unitOpp,mul_one] at val
  have ub : ν 4*ν b=1 := by simpa using unitB
  rw [ub,one_mul] at val
  refine ⟨ν (y*X-x*Y)/ν s,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ((map_ne_zero ν).mpr ns) ((map_ne_zero ν).mpr ns)),←pow_two,←pow_two]
  exact val

/-- The two opposite tangents have no common point on the smooth residue conic
when the base point has nonzero last coordinate. -/
theorem opposite_tangents_no_common_zero {F : Type*} [Field F]
    (b r x y z X Y Z : F) (n2 : (2:F) ≠ 0) (nb : b ≠ 0) (nr : r ≠ 0) (nz : z ≠ 0)
    (base : x^2=4*b*y^2+r*z^2) (pt : X^2=4*b*Y^2+r*Z^2)
    (left : conicPolar b r x y z X Y Z=0) (right : conicPolar b r x y (-z) X Y Z=0) :
    X=0 ∧ Y=0 ∧ Z=0 := by
  unfold conicPolar at left right
  have zz : (2*r*z)*Z=0 := by linear_combination right-left
  have z0 := (mul_eq_zero.mp zz).resolve_left (mul_ne_zero (mul_ne_zero n2 nr) nz)
  subst Z
  have yy : (4*b*r*z^2)*Y^2=0 := by
    linear_combination (x*X+4*b*y*Y)*left-4*b*Y^2*base-x^2*pt
  have n4 : (4:F) ≠ 0 := by simpa [show (4:F)=2*2 by ring] using (mul_ne_zero n2 n2)
  have ny := (mul_eq_zero.mp yy).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero n4 nb) nr) (pow_ne_zero 2 nz))
  simp at ny
  subst Y
  simpa using pt

end DyadicDescent
#print axioms DyadicDescent.square_valuation_of_opposite_tangent_unit
#print axioms DyadicDescent.opposite_tangents_no_common_zero

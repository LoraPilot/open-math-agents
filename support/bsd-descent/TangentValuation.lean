import QuarticTangents
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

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

open IsLocalRing

theorem primitive_tangent_unit {R : Type*} [CommRing R] [IsLocalRing R]
    (b r x y z X Y Z : R) (n2 : IsUnit (2:R)) (nb : IsUnit b) (nr : IsUnit r) (nz : IsUnit z)
    (base : x^2=4*b*y^2+r*z^2) (pt : X^2=4*b*Y^2+r*Z^2)
    (prim : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) :
    IsUnit (conicPolar b r x y z X Y Z) ∨ IsUnit (conicPolar b r x y (-z) X Y Z) := by
  let j := residue R
  have un (t : R) : j t ≠ 0 ↔ IsUnit t := residue_ne_zero_iff_isUnit t
  by_contra! neither
  have lt := not_not.mp (mt (un _).mp neither.1)
  have rt := not_not.mp (mt (un _).mp neither.2)
  have bad := opposite_tangents_no_common_zero (j b) (j r) (j x) (j y) (j z) (j X) (j Y) (j Z)
    (by simpa [map_ofNat] using (un _).mpr n2) ((un _).mpr nb) ((un _).mpr nr) ((un _).mpr nz)
    (by simpa [map_ofNat] using congrArg j base) (by simpa [map_ofNat] using congrArg j pt)
    (by simpa [conicPolar,map_ofNat] using lt) (by simpa [conicPolar,map_ofNat] using rt)
  rcases prim with h|h|h
  · exact (un _).mpr h bad.1
  · exact (un _).mpr h bad.2.1
  · exact (un _).mpr h bad.2.2

/-- A primitive integral conic point forces an unramified twist including the exceptional tangent fiber. -/
theorem square_valuation_of_primitive_tangent {F Γ R : Type*}
    [Field F] [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (b r x y z X Y Z : R)
    (n2 : IsUnit (2:R)) (nb : IsUnit b) (nr : IsUnit r) (nz : IsUnit z)
    (base : x^2=4*b*y^2+r*z^2) (pt : X^2=4*b*Y^2+r*Z^2)
    (prim : IsUnit X ∨ IsUnit Y ∨ IsUnit Z) (c s h : F)
    (ev : algebraMap R F (conicPolar b r x y z X Y Z)=c*s^2)
    (quad : algebraMap R F (4*b)*h^2=2*c*algebraMap R F (x*X-4*b*y*Y)-c^2*s^2) : IsSquare (ν c) := by
  let j := algebraMap R F
  rcases primitive_tangent_unit b r x y z X Y Z n2 nb nr nz base pt prim with hu|hu
  · have unit := ints.one_of_isUnit hu
    rw [ev,map_mul,map_pow] at unit
    have ns : s ≠ 0 := by rintro rfl; simp at unit
    refine ⟨(ν s)⁻¹,?_⟩
    rw [←mul_inv_rev,←pow_two,←one_div,eq_div_iff (pow_ne_zero _ ((map_ne_zero ν).mpr ns))]
    exact unit
  · have n4 : IsUnit (4:R) := by rw [show (4:R)=2*2 by ring]; exact n2.mul n2
    have both : j (4*b)*h^2=c*j (conicPolar b r x y (-z) X Y Z) := by
      change j (conicPolar b r x y z X Y Z)=c*s^2 at ev
      change j (4*b)*h^2=2*c*j (x*X-4*b*y*Y)-c^2*s^2 at quad
      simp only [conicPolar,map_sub,map_mul,map_neg] at ev quad ⊢
      linear_combination quad+c*ev
    have val := congrArg ν both
    rw [map_mul ν, map_pow ν, map_mul ν c,ints.one_of_isUnit (n4.mul nb),ints.one_of_isUnit hu,one_mul,mul_one] at val
    exact ⟨ν h,by rw [←pow_two]; exact val.symm⟩

end DyadicDescent
#print axioms DyadicDescent.square_valuation_of_opposite_tangent_unit
#print axioms DyadicDescent.opposite_tangents_no_common_zero
#print axioms DyadicDescent.primitive_tangent_unit
#print axioms DyadicDescent.square_valuation_of_primitive_tangent

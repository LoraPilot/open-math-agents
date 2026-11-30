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

theorem normalize_quartic_pair {F Γ R : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (u v : F) (n : u ≠ 0 ∨ v ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ ∃ U V : R, algebraMap R F U=t*u ∧ algebraMap R F V=t*v ∧
      (U=1 ∨ V=1) := by
  have chart (x y : F) (h : ν y ≤ ν x) (nonzero : x ≠ 0 ∨ y ≠ 0) :
      ∃ t : F, t ≠ 0 ∧ ∃ Y : R, t*x=1 ∧ algebraMap R F Y=t*y := by
    have nx : x ≠ 0 := by
      rintro rfl
      have yy : ν y = 0 := by simpa using h
      exact nonzero.elim (fun f => f rfl) (fun f => (map_ne_zero ν).mpr f yy)
    have val : ν (y/x) ≤ 1 := by
      rw [map_div₀,div_le_iff₀ (pos_iff_ne_zero.mpr ((map_ne_zero ν).mpr nx)),one_mul]
      exact h
    obtain ⟨Y,hY⟩ := ints.exists_of_le_one val
    exact ⟨x⁻¹,inv_ne_zero nx,Y,inv_mul_cancel₀ nx,by simpa [div_eq_inv_mul] using hY⟩
  rcases le_total (ν v) (ν u) with h|h
  · obtain ⟨t,nt,V,one,eq⟩ := chart u v h n
    exact ⟨t,nt,1,V,by simpa using one.symm,eq,Or.inl rfl⟩
  · obtain ⟨t,nt,U,one,eq⟩ := chart v u h n.symm
    exact ⟨t,nt,U,1,eq,by simpa using one.symm,Or.inr rfl⟩

theorem normalized_quartic_primitive {R : Type*} [CommRing R] [IsLocalRing R]
    (a r U V : R) (hr : IsUnit r) (n : U=1 ∨ V=1) :
    IsUnit (r*U^2-a*V^2) ∨ IsUnit (V^2) := by
  by_cases hv : IsUnit V
  · exact Or.inr (hv.pow 2)
  · have v0 := not_not.mp (mt (IsLocalRing.residue_ne_zero_iff_isUnit V).mp hv)
    have u1 : U=1 := n.resolve_right (fun e => hv (e ▸ isUnit_one))
    apply Or.inl
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    simpa [u1,v0] using (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hr

theorem integral_conic_last_coordinate {F Γ R : Type*}
    [Field F] [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (b r X Y : R) (Z : F) (nr : IsUnit r)
    (eq : algebraMap R F (X^2-4*b*Y^2)=algebraMap R F r*Z^2) :
    ∃ W : R, algebraMap R F W=Z := by
  apply ints.exists_of_le_one
  have hh := ints.map_le_one (X^2-4*b*Y^2)
  rw [eq,map_mul,map_pow,ints.one_of_isUnit nr,one_mul] at hh
  by_contra! large
  exact (not_lt_of_ge hh) (by simpa [pow_two] using one_lt_mul_of_lt_of_le large large.le)


/-- Any field point on a tangent lift has square-valued twist at good reduction. -/
theorem square_valuation_of_tangent_lift {F Γ R : Type*}
    [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (a b r x y z : R)
    (n2 : IsUnit (2:R)) (nb : IsUnit b) (nr : IsUnit r) (nz : IsUnit z)
    (base : x^2=4*b*y^2+r*z^2) (c u v s h : F) (n : u ≠ 0 ∨ v ≠ 0)
    (cross : s*h=algebraMap R F y*(algebraMap R F r*u^2-algebraMap R F a*v^2)-algebraMap R F x*v^2)
    (quad : algebraMap R F (4*b)*h^2=2*c*(algebraMap R F x*(algebraMap R F r*u^2-algebraMap R F a*v^2)-
      algebraMap R F (4*b*y)*v^2)-c^2*s^2) : IsSquare (ν c) := by
  let j := algebraMap R F
  obtain ⟨t,_,U,V,hU,hV,one⟩ := normalize_quartic_pair ν ints u v n
  let X := r*U^2-a*V^2
  let Y := V^2
  have Xeq : j X=t^2*(j r*u^2-j a*v^2) := by simp [X,j,hU,hV]; ring
  have Yeq : j Y=t^2*v^2 := by simp [Y,j,hV]; ring
  have q := tangent_quadrics_quartic_image (j a) (j b) (j r) (j x) (j y) (j z) c u v s h
    (by simpa [map_ofNat] using congrArg j base) (nr.map j).ne_zero (nz.map j).ne_zero cross
    (by simpa [j,map_ofNat] using quad)
  obtain ⟨w,curve,tangent⟩ := q
  have eq : j (X^2-4*b*Y^2)=j r*(t^2*w)^2 := by
    simp only [map_sub,map_pow,map_mul,map_ofNat,Xeq,Yeq]
    linear_combination -t^4*curve
  obtain ⟨W,hW⟩ := integral_conic_last_coordinate ν ints b r X Y _ nr eq
  have pt : X^2=4*b*Y^2+r*W^2 := by
    apply ints.hom_inj
    change j (X^2)=j (4*b*Y^2+r*W^2)
    change j W=_ at hW
    simp only [map_add,map_mul,map_pow,hW]
    simp only [map_sub,map_mul,map_pow] at eq
    linear_combination eq
  apply square_valuation_of_primitive_tangent ν ints b r x y z X Y W n2 nb nr nz base pt
    ((normalized_quartic_primitive a r U V nr one).imp_right Or.inl) c (t*s) (t*h)
  · change j (conicPolar b r x y z X Y W)=_
    change j W=_ at hW
    unfold conicPolar at tangent ⊢
    simp only [map_sub,map_mul,map_ofNat,Xeq,Yeq,hW]
    linear_combination t^2*tangent
  · change j (4*b)*(t*h)^2=2*c*j (x*X-4*b*y*Y)-c^2*(t*s)^2
    change j (4*b)*h^2=2*c*(j x*(j r*u^2-j a*v^2)-j (4*b*y)*v^2)-c^2*s^2 at quad
    simp only [map_mul,map_sub,Xeq,Yeq] at quad ⊢
    linear_combination t^2*quad

end DyadicDescent
#print axioms DyadicDescent.square_valuation_of_opposite_tangent_unit
#print axioms DyadicDescent.opposite_tangents_no_common_zero
#print axioms DyadicDescent.primitive_tangent_unit
#print axioms DyadicDescent.square_valuation_of_primitive_tangent
#print axioms DyadicDescent.normalize_quartic_pair
#print axioms DyadicDescent.normalized_quartic_primitive
#print axioms DyadicDescent.integral_conic_last_coordinate
#print axioms DyadicDescent.square_valuation_of_tangent_lift

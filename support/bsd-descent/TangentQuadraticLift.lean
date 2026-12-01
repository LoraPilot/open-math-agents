import TangentDualClass
import TangentDualProjection
import TangentIsogenousCocycle

/-! The tangent construction lifts the given quadratic class under the normalized dual. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem tangent_quadratic_lift {K : Type} [Field K] [CharZero K] (a b r X Y Z c : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t B v : AlgebraicClosure K)
    (nt : t ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (tr : t^2=algebraMap K _ r)
    (Br : B^2=algebraMap K _ b)
    (vr : v^2=algebraMap K _ b*(algebraMap K _ X+t*algebraMap K _ Z)*algebraMap K _ c)
    (base : X^2=4*b*Y^2+r*Z^2) (nm : 2*b*Y*c ≠ 0)
    (hP : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (q : cocycles (descentModel a b).galoisRepresentation 1)
    (hq : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ q g =
      if g.toAlgHom t=t then 0 else Point.some 0 0 hP) :
    ∃ z : cocycles (descentModel (-2*a) (a^2-4*b)).galoisRepresentation 1,
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom (π _ 1 z) = π _ 1 q := by
  let A := algebraMap K (AlgebraicClosure K)
  obtain ⟨hT,hU,z,hz⟩ := tangent_isogenous_cocycle a b r X Y Z c hb hd t B v nt nB nv tr Br vr base nm
  obtain ⟨_,_,_,twoU,_⟩ := tangent_geometric_sign_generators a b hb hd B Br
  have nx : A a + 2*B ≠ 0 := by
    intro h
    have h' : A a = -(2*B) := eq_neg_of_add_eq_zero_left h
    have d : (A a)^2 - 4*A b ≠ 0 := by simpa [A,map_ofNat] using (map_ne_zero A).mpr hd
    apply d
    rw [h', ←Br]
    ring
  refine ⟨z,tangent_dual_class a b hb hd t _ B v _ _ _ ?_ ?_ z q hz hq⟩
  · exact (descentDual_kernel a b hb hd _ hT).mpr (Or.inr rfl)
  · apply tangent_dual_projection hb hd _ hT hP (by intro h; cases h) _ twoU
    intro eq
    exact nx ((Point.some.injEq ..).mp eq).1

theorem quadratic_lift_of_conic_point {K : Type} [Field K] [CharZero K] (a b r X Y Z c : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t : AlgebraicClosure K)
    (nt : t ≠ 0) (tr : t^2=algebraMap K _ r)
    (base : X^2=4*b*Y^2+r*Z^2) (nm : 2*b*Y*c ≠ 0)
    (hP : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (q : cocycles (descentModel a b).galoisRepresentation 1)
    (hq : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ q g =
      if g.toAlgHom t=t then 0 else Point.some 0 0 hP) :
    ∃ z : cocycles (descentModel (-2*a) (a^2-4*b)).galoisRepresentation 1,
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom (π _ 1 z) = π _ 1 q := by
  let A := algebraMap K (AlgebraicClosure K)
  obtain ⟨B,Br⟩ := IsAlgClosed.exists_pow_nat_eq (A b) (n := 2) (by decide)
  obtain ⟨v,vr⟩ := IsAlgClosed.exists_pow_nat_eq (A b*(A X+t*A Z)*A c) (n := 2) (by decide)
  have nB : B ≠ 0 := fun h => (map_ne_zero A |>.mpr hb) (by simpa [h] using Br.symm)
  have nc : c ≠ 0 := by rintro rfl; simp at nm
  have ny : Y ≠ 0 := by rintro rfl; simp at nm
  have prod : (A X+t*A Z)*(A X-t*A Z) = 4*A b*(A Y)^2 := by
    have eq := congrArg A base
    simp only [map_pow,map_add,map_mul,map_ofNat] at eq
    change t^2 = A r at tr
    linear_combination eq - (A Z)^2*tr
  have plus : A X+t*A Z ≠ 0 := by
    intro h
    simp [h,hb,ny] at prod
  have nv : v ≠ 0 := fun h => (mul_ne_zero (mul_ne_zero ((map_ne_zero A).mpr hb) plus)
    ((map_ne_zero A).mpr nc)) (by simpa [h] using vr.symm)
  exact tangent_quadratic_lift a b r X Y Z c hb hd t B v nt nB nv tr Br vr base nm hP q hq

end DyadicDescent
#print axioms DyadicDescent.tangent_quadratic_lift

#print axioms DyadicDescent.quadratic_lift_of_conic_point

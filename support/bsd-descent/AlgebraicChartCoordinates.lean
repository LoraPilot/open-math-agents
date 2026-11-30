import QuarticTangents
import Mathlib.FieldTheory.AlgebraicClosure

namespace DyadicDescent

/-- Once the abscissa is algebraic, all three remaining affine coordinates are algebraic,
including at zeros of the tangent form. -/
theorem algebraic_tangent_chart_coordinates {K V : Type*} [Field K] [Field V] [CharZero V]
    [Algebra K V] (a b r X Y Z c : algebraicClosure K V) (u w s h : V)
    (hu : IsAlgebraic K u) (nr : (r : V) ≠ 0) (nc : (c : V) ≠ 0) (nb : (b : V) ≠ 0)
    (curve : (r : V)*w^2=(r : V)^2*u^4-2*(a : V)*(r : V)*u^2+((a : V)^2-4*(b : V)))
    (ev : conicPolar (b : V) (r : V) (X : V) (Y : V) (Z : V) ((r : V)*u^2-a) 1 w=c*s^2)
    (quad : 4*(b : V)*h^2=2*(c : V)*((X : V)*((r : V)*u^2-a)-4*(b : V)*Y)-(c : V)^2*s^2) :
    IsAlgebraic K w ∧ IsAlgebraic K s ∧ IsAlgebraic K h := by
  let U : algebraicClosure K V := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  have root (v : V) (d : algebraicClosure K V) (eq : v^2 = (d : V)) : IsAlgebraic K v := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [eq]
    exact mem_algebraicClosure_iff.mp d.property
  have two : ((2 : algebraicClosure K V) : V) = 2 := map_ofNat (algebraicClosure K V).val 2
  have four : ((4 : algebraicClosure K V) : V) = 4 := map_ofNat (algebraicClosure K V).val 4
  have hw := root w ((r^2*U^4-2*a*r*U^2+(a^2-4*b))/r) (by
    change w^2 = _ / (r : V)
    apply (eq_div_iff nr).mpr
    simp [U,two,four] <;> linear_combination curve)
  let W : algebraicClosure K V := ⟨w,mem_algebraicClosure_iff.mpr hw⟩
  have hs := root s ((X*(r*U^2-a)-4*b*Y-r*Z*W)/c) (by
    apply (eq_div_iff nc).mpr
    unfold conicPolar at ev
    simp [U,W,two,four] <;> linear_combination -ev)
  let S : algebraicClosure K V := ⟨s,mem_algebraicClosure_iff.mpr hs⟩
  refine ⟨hw,hs,root h ((2*c*(X*(r*U^2-a)-4*b*Y)-c^2*S^2)/(4*b)) ?_⟩
  apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : V) ≠ 0) nb)).mpr
  simp [U,S,two,four] <;> linear_combination quad

end DyadicDescent
#print axioms DyadicDescent.algebraic_tangent_chart_coordinates

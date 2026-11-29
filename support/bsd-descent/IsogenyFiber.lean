import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

namespace IsogenyFiber

variable {K : Type*} [Field K] [CharZero K]

def curve (b : K) : WeierstrassCurve.Affine K := ⟨0,0,0,b,0⟩

omit [CharZero K] in
theorem on_curve (b x y : K) : (curve b).Equation x y ↔ y^2 = x^3 + b*x := by
  simp [WeierstrassCurve.Affine.equation_iff,curve]

def imageX (a x : K) := x + a/x
def imageY (a x y : K) := y*(1-a/x^2)

omit [CharZero K] in
theorem maps_to_dual (a x y : K) (hx : x ≠ 0) (H : (curve a).Equation x y) :
    (curve (-4*a)).Equation (imageX a x) (imageY a x y) := by
  rw [on_curve] at H ⊢
  unfold imageX imageY
  field_simp [hx]
  linear_combination (x^2-a)^2 * H

theorem fiber (a X Y t : K) (ha : a ≠ 0) (ht : t ≠ 0) (hX : X = t^2)
    (H : (curve (-4*a)).Equation X Y) :
    ∃ x y : K, x ≠ 0 ∧ (curve a).Equation x y ∧ imageX a x = X ∧ imageY a x y = Y ∧
      x = (X+Y/t)/2 ∧ y=t*x := by
  rw [on_curve] at H
  subst X
  let x := (t^2+Y/t)/2
  let z := (t^2-Y/t)/2
  have prod : x*z = a := by
    dsimp [x,z]
    field_simp [ht]
    linear_combination -H
  have hx : x ≠ 0 := fun h => ha (by rw [← prod,h,zero_mul])
  have sum : x+z=t^2 := by dsimp [x,z]; ring
  have diff : t*(x-z)=Y := by dsimp [x,z]; field_simp [ht]; ring
  refine ⟨x,t*x,hx,?_,?_,?_,rfl,rfl⟩
  · rw [on_curve,← prod]
    linear_combination -x^2 * sum
  · unfold imageX; rw [← prod]; field_simp [hx]; linear_combination x*sum
  · rw [← diff]; unfold imageY; rw [← prod]; field_simp [hx]

omit [CharZero K] in
theorem square_of_image (a x y : K) (hx : x ≠ 0) (H : (curve a).Equation x y) :
    imageX a x = (y/x)^2 := by
  rw [on_curve] at H
  unfold imageX
  field_simp [hx]
  linear_combination -H

theorem smooth (a : K) (ha : a ≠ 0) {x y : K} (H : (curve a).Equation x y) :
    (curve a).Nonsingular x y := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp H
  simp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha]

def kernelPoint (a : K) (ha : a ≠ 0) : (curve a).Point :=
  .some 0 0 (smooth a ha ((on_curve _ _ _).mpr (by ring)))

theorem conjugate_lift [DecidableEq K] (a X Y t : K) (ha : a ≠ 0) (ht : t ≠ 0)
    (hX : X=t^2) (H : (curve (-4*a)).Equation X Y) (σ : K ≃+* K)
    (sa : σ a=a) (sx : σ X=X) (sy : σ Y=Y) (st : σ t= -t) :
    ∃ x y : K, ∃ hP : (curve a).Nonsingular x y,
      ∃ hQ : (curve a).Nonsingular (σ x) (σ y),
      x = (X+Y/t)/2 ∧ y=t*x ∧ imageX a x = X ∧ imageY a x y = Y ∧
      WeierstrassCurve.Affine.Point.some (σ x) (σ y) hQ -
        WeierstrassCurve.Affine.Point.some x y hP = kernelPoint a ha := by
  obtain ⟨x,y,hx,e,ix,iy,xf,yf⟩ := fiber a X Y t ha ht hX H
  have xx : σ x = (X-Y/t)/2 := by
    conv_lhs => rw [xf]
    simp [sx,sy,st,sub_eq_add_neg,map_ofNat,div_neg]
  have sum : σ x = X-x := by rw [xx,xf]; ring
  have hcon : (curve a).Equation (σ x) (σ y) := by
    apply (on_curve _ _ _).mpr
    have eq := (on_curve _ _ _).mp e
    simpa [sa] using congrArg σ eq
  let P := smooth a ha e
  let Q := smooth a ha hcon
  refine ⟨x,y,P,Q,xf,yf,ix,iy,?_⟩
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm, kernelPoint, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  congr 1
  · simp [curve,yf, hx]
    rw [sum,hX]
  · simp [WeierstrassCurve.Affine.addY,
      curve,yf,hx,st,sum,hX]
    ring

end IsogenyFiber
#print axioms IsogenyFiber.fiber

#print axioms IsogenyFiber.conjugate_lift

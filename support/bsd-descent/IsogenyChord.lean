import TwoIsogeny

namespace IsogenyFiber
open scoped Classical
open WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem image_line (a l c x : K) (hc : c ≠ 0) (hx : x ≠ 0)
    (H : (l*x+c)^2=x^3+a*x) :
    imageY a x (l*x+c) = (l-a/c)*imageX a x + (c+a*l^2/c) := by
  unfold imageX imageY
  field_simp [hc,hx]
  linear_combination -a*H

theorem add_secant (a x y s t : K) (ha : a ≠ 0) (hx : x ≠ 0) (hs : s ≠ 0)
    (hne : x ≠ s) (him : imageX a x ≠ imageX a s)
    (P : (curve a).Nonsingular x y) (Q : (curve a).Nonsingular s t) :
    twoIsogeny a ha (.some x y P + .some s t Q) =
      twoIsogeny a ha (.some x y P) + twoIsogeny a ha (.some s t Q) := by
  let l := (y-t)/(x-s)
  let c := y-l*x
  let z := l^2-x-s
  have yl : l*x+c=y := by dsimp [c]; ring
  have tl : l*s+c=t := by dsimp [c,l]; field_simp [sub_ne_zero.mpr hne]; ring
  have e1 : (l*x+c)^2=x^3+a*x := yl ▸ (on_curve _ _ _).mp P.1
  have e2 : (l*s+c)^2=s^3+a*s := tl ▸ (on_curve _ _ _).mp Q.1
  have hc : c ≠ 0 := by
    intro h; apply him
    simp only [h,add_zero] at yl tl
    rw [square_of_image _ _ _ hx P.1,square_of_image _ _ _ hs Q.1,← yl,← tl]
    simp [hx,hs]
  have pair : x*s+x*z+s*z=a-2*l*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    dsimp [z]
    linear_combination e1-e2
  have prod : x*s*z=c^2 := by
    linear_combination (norm := (dsimp [z]; ring)) x*pair-e1
  have nz : z ≠ 0 := fun h => (pow_ne_zero 2 hc) (by rw [← prod,h,mul_zero])
  have e3 : (l*z+c)^2=z^3+a*z := by
    linear_combination (norm := (dsimp [z]; ring)) z*pair-prod
  let L := l-a/c
  let C := c+a*l^2/c
  have ly : imageY a x y=L*imageX a x+C := yl ▸ image_line a l c x hc hx e1
  have lt : imageY a s t=L*imageX a s+C := tl ▸ image_line a l c s hc hs e2
  have lz : imageY a z (l*z+c)=L*imageX a z+C := image_line a l c z hc nz e3
  have sum : imageX a x+imageX a s+imageX a z=L^2 := by
    have frac : a/x+a/s+a/z=a*(x*s+x*z+s*z)/(x*s*z) := by field_simp [hx,hs,nz]; ring
    calc
      _ = (x+s+z)+(a/x+a/s+a/z) := by unfold imageX; ring
      _ = _ := by rw [frac,pair,prod]; dsimp [L,z]; field_simp [hc]; ring
  have slope : (curve (-4*a)).slope (imageX a x) (imageX a s) (imageY a x y) (imageY a s t) = L := by
    rw [slope_of_X_ne him,ly,lt]; field_simp [sub_ne_zero.mpr him]; ring
  have origSlope : (curve a).slope x s y t=l := slope_of_X_ne hne
  have ox : (curve a).addX x s l=z := by simp [curve,z]
  have oy : (curve a).addY x s y l= -(l*z+c) := by simp [addY,negAddY,curve,c]; ring
  rw [Point.add_of_X_ne hne]
  simp only [twoIsogeny,origSlope,ox,oy,dif_neg nz,dif_neg hx,dif_neg hs,Point.add_of_X_ne him,slope]
  congr 1
  · simp [curve]; linear_combination sum
  · have neg : imageY a z (-(l*z+c)) = -imageY a z (l*z+c) := by unfold imageY; ring
    rw [neg,lz]; simp [addY,negAddY,curve,ly]
    linear_combination -L*sum

end IsogenyFiber
#print axioms IsogenyFiber.add_secant

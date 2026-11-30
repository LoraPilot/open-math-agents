import GeneralIsogenyPoint

namespace DyadicDescent
variable {K : Type*} [Field K]

/-- A source chord away from (0,0) maps onto a target line. The same
identity applies to each of its intersections, including a tangency. -/
theorem descent_chord_image (a b l c x : K) (hc : c ≠ 0) (hx : x ≠ 0)
    (h : (l*x+c)^2 = x^3+a*x^2+b*x) :
    (l*x+c)*(1-b/x^2) =
      (l-b/c)*((l*x+c)/x)^2 + (c+b*l^2/c-a*l) := by
  field_simp [hx,hc]
  grind

/-- The images of the three intersections have the abscissa sum required
by the chord law on the target model with quadratic coefficient -2a. -/
theorem descent_chord_abscissae (a b l c x s z : K) (hc : c ≠ 0)
    (sum : x+s+z=l^2-a) (pair : x*s+x*z+s*z=b-2*l*c) (prod : x*s*z=c^2) :
    (x+a+b/x)+(s+a+b/s)+(z+a+b/z) = (l-b/c)^2+2*a := by
  have nz : x*s*z ≠ 0 := prod.trans_ne (pow_ne_zero 2 hc)
  have hx : x ≠ 0 := fun h => nz (by simp [h])
  have hs : s ≠ 0 := fun h => nz (by simp [h])
  have hz : z ≠ 0 := fun h => nz (by simp [h])
  have frac : b/x+b/s+b/z=b*(x*s+x*z+s*z)/(x*s*z) := by
    field_simp [hx,hs,hz]
    ring
  calc
    _ = (x+s+z)+3*a+(b/x+b/s+b/z) := by ring
    _ = _ := by rw [frac,sum,pair,prod]; field_simp [hc]; ring

open WeierstrassCurve.Affine
open scoped Classical

theorem descentIsogeny_add_secant [CharZero K] (a b x y s t : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hx : x ≠ 0) (hs : s ≠ 0)
    (hne : x ≠ s) (him : (y/x)^2 ≠ (t/s)^2)
    (P : (descentModel a b).Nonsingular x y) (Q : (descentModel a b).Nonsingular s t) :
    descentIsogeny a b hb hd (.some x y P + .some s t Q) =
      descentIsogeny a b hb hd (.some x y P) + descentIsogeny a b hb hd (.some s t Q) := by
  let l := (y-t)/(x-s)
  let c := y-l*x
  let z := l^2-a-x-s
  have yl : l*x+c=y := by dsimp [c]; ring
  have tl : l*s+c=t := by dsimp [c,l]; field_simp [sub_ne_zero.mpr hne]; ring
  have e1 : (l*x+c)^2=x^3+a*x^2+b*x := by rw [yl]; simpa [equation_iff,descentModel] using P.1
  have e2 : (l*s+c)^2=s^3+a*s^2+b*s := by rw [tl]; simpa [equation_iff,descentModel] using Q.1
  have hc : c ≠ 0 := by
    intro h
    apply him
    rw [← yl,← tl,h]
    simp [hx,hs]
  have pair : x*s+x*z+s*z=b-2*l*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    dsimp [z]
    linear_combination e1-e2
  have prod : x*s*z=c^2 := by linear_combination (norm := (dsimp [z]; ring)) x*pair-e1
  have nz : z ≠ 0 := fun h => (pow_ne_zero 2 hc) (by rw [← prod,h,mul_zero])
  have e3 : (l*z+c)^2=z^3+a*z^2+b*z := by
    linear_combination (norm := (dsimp [z]; ring)) z*pair-prod
  let L := l-b/c
  have line1 := descent_chord_image a b l c x hc hx e1
  have line2 := descent_chord_image a b l c s hc hs e2
  rw [yl] at line1
  rw [tl] at line2
  have line3 := descent_chord_image a b l c z hc nz e3
  have ab (u v : K) (hu : u≠0) (e : v^2=u^3+a*u^2+b*u) : (v/u)^2=u+a+b/u := by
    field_simp [hu]; grind
  have sum := descent_chord_abscissae a b l c x s z hc (by dsimp [z]; ring) pair prod
  rw [← ab x y hx (yl ▸ e1), ← ab s t hs (tl ▸ e2), ← ab z _ nz e3] at sum
  have slope : (descentModel (-2*a) (a^2-4*b)).slope ((y/x)^2) ((t/s)^2)
      (y*(1-b/x^2)) (t*(1-b/s^2)) = L := by
    rw [slope_of_X_ne him,line1,line2]
    apply (div_eq_iff (sub_ne_zero.mpr him)).mpr; dsimp [L]; ring
  have ox : (descentModel a b).addX x s l=z := by simp [descentModel,z]
  have oy : (descentModel a b).addY x s y l= -(l*z+c) := by
    simp [addY,negAddY,descentModel,c,z]; ring
  rw [Point.add_of_X_ne hne]
  simp only [descentIsogeny,slope_of_X_ne hne,show (y-t)/(x-s)=l from rfl,ox,oy,
    dif_neg nz,dif_neg hx,dif_neg hs,Point.add_of_X_ne him,slope,Point.some.injEq]
  constructor
  · simp [addX,descentModel,L] at *
    linear_combination sum
  · simp [addY,negAddY,negY,addX,descentModel,L] at *
    linear_combination -line3 + line1 - (l-b/c)*sum

end DyadicDescent
#print axioms DyadicDescent.descent_chord_image
#print axioms DyadicDescent.descent_chord_abscissae
#print axioms DyadicDescent.descentIsogeny_add_secant

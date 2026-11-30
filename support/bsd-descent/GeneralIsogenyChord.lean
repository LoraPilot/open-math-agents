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

end DyadicDescent
#print axioms DyadicDescent.descent_chord_image
#print axioms DyadicDescent.descent_chord_abscissae

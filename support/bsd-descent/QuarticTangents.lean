import Mathlib.Tactic.Ring

/-! Tangent evaluations on the conic obtained by completing the descent quartic's square. -/

namespace DyadicDescent
variable {K : Type*} [CommRing K]

def conicPolar (b r x y z X Y Z : K) : K := x*X-4*b*y*Y-r*z*Z

theorem quartic_on_conic (a b r u v w : K)
    (h : r*w^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*b)*v^4) :
    conicPolar b r (r*u^2-a*v^2) (v^2) w (r*u^2-a*v^2) (v^2) w = 0 := by
  unfold conicPolar
  rw [show r*w*w=r*w^2 by ring,h]
  ring

/-- The ratio of two tangent evaluations has a fixed squareclass away from their zeros. -/
theorem conic_tangent_product (b r x y z X Y Z u v w : K)
    (hA : conicPolar b r x y z x y z = 0)
    (hB : conicPolar b r X Y Z X Y Z = 0)
    (hP : conicPolar b r u v w u v w = 0) :
    2*conicPolar b r x y z X Y Z * conicPolar b r x y z u v w * conicPolar b r X Y Z u v w =
      4*b*r*(x*(Y*w-Z*v)-y*(X*w-Z*u)+z*(X*v-Y*u))^2 := by
  let F := conicPolar b r
  have gram : 4*b*r*(x*(Y*w-Z*v)-y*(X*w-Z*u)+z*(X*v-Y*u))^2 =
      F x y z x y z * F X Y Z X Y Z * F u v w u v w +
      2*F x y z X Y Z * F x y z u v w * F X Y Z u v w -
      F x y z x y z * (F X Y Z u v w)^2 - F X Y Z X Y Z * (F x y z u v w)^2 -
      F u v w u v w * (F x y z X Y Z)^2 := by
    unfold F conicPolar
    ring
  simpa [F,hA,hB,hP] using gram.symm

end DyadicDescent
#print axioms DyadicDescent.quartic_on_conic
#print axioms DyadicDescent.conic_tangent_product

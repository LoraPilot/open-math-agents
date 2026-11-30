import QuarticTangents
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace DyadicDescent

/-- A square root of the lifted abscissa explicitly inverts the normalized
dual isogeny. This formula also applies when the starting ordinate is zero. -/
theorem normalized_dual_preimage_radical {F : Type*} [Field F] [CharZero F]
    (a b k y : F) (nk : k ≠ 0) (hd : a^2-4*b ≠ 0)
    (curve : y^2=(k^2)^3+a*(k^2)^2+b*k^2) :
    let X := 2*k^2+a+2*y/k
    let Y := 2*k*X
    X ≠ 0 ∧ Y^2=X^3-2*a*X^2+(a^2-4*b)*X ∧
      (Y/X)^2/4=k^2 ∧ Y*(1-(a^2-4*b)/X^2)/8=y := by
  intro X Y
  have quad : X^2-(4*k^2+2*a)*X+(a^2-4*b)=0 := by
    unfold X
    field_simp
    linear_combination 4*curve
  have nx : X ≠ 0 := fun h => hd (by simpa [h] using quad)
  refine ⟨nx,?_,?_,?_⟩
  · unfold Y
    linear_combination -X*quad
  · unfold Y
    field_simp
    ring
  · have val : k*X=k*(2*k^2+a)+2*y := by unfold X; field_simp
    unfold Y
    field_simp
    linear_combination 4*X*val-2*k*quad

/-- A local square multiplier has norm -1/(2bYc), fixing the conjugation
sign needed to compare the local point with the global cochain. -/
theorem local_tangent_multiplier_norm {F : Type*} [Field F] [CharZero F]
    (b t X Y Z P w s c : F) (base : X^2=4*b*Y^2+t^2*Z^2)
    (pt : P^2=4*b+t^2*w^2) (ev : conicPolar b (t^2) X Y Z P 1 w=c*s^2)
    (good : 2*b*Y*c ≠ 0) (ns : s ≠ 0) (plus : X+t*Z ≠ 0) (minus : X-t*Z ≠ 0) :
    let l := fun q : F => (Y*(P+q*w)-(X+q*Z))/(s*(X+q*Z)*c)
    l t*l (-t)*(2*b*Y*c) = -1 := by
  have nc : c ≠ 0 := fun h => good (by simp [h])
  unfold conicPolar at ev
  dsimp
  simp only [neg_mul,←sub_eq_add_neg]
  field_simp [minus,plus,ns,nc]
  linear_combination (2*b*Y)*(base + Y^2*pt - 2*Y*ev) + c*s^2*base

end DyadicDescent
#print axioms DyadicDescent.normalized_dual_preimage_radical
#print axioms DyadicDescent.local_tangent_multiplier_norm

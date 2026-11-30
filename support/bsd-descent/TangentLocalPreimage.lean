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
end DyadicDescent
#print axioms DyadicDescent.normalized_dual_preimage_radical

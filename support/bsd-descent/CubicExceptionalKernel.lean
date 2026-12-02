import CubicDivisionRootDichotomy
import ExceptionalDualModel
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! A genuinely new cubic two-division root cannot give an exceptional dual. -/
namespace DyadicDescent
open Polynomial WeierstrassCurve

theorem cubic_new_root_dual_c6_ne (E : Affine ℚ)
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (degree : Module.finrank ℚ L = 3) (r : L) (newRoot : r ∉ (algebraMap ℚ L).range)
    (source : (descentModel (3*r + algebraMap ℚ L E.b₂/4)
      (3*r^2 + algebraMap ℚ L E.b₂*r/2 + algebraMap ℚ L E.b₄/2)).c₆ ≠ 0) :
    let a := 3*r + algebraMap ℚ L E.b₂/4
    let b := 3*r^2 + algebraMap ℚ L E.b₂*r/2 + algebraMap ℚ L E.b₄/2
    (descentModel (-2*a) (a^2-4*b)).c₆ ≠ 0 := by
  intro a b dual
  have eq := (exceptional_dual_model a b source dual).1
  simp [a,b] at eq
  let p : ℚ[X] := C (-99) * X^2 + C (-33*E.b₂/2) * X + C (E.b₂^2/16-18*E.b₄)
  have pd : p.natDegree = 2 := natDegree_quadratic (by norm_num)
  have root : aeval r p = 0 := by
    simp [p]
    linear_combination eq
  have bound := natDegree_le_of_dvd (minpoly.dvd ℚ r root)
    (show p ≠ 0 by intro h; simp [h] at pd)
  rw [pd] at bound
  have divides := minpoly.degree_dvd (IsIntegral.of_finite ℚ r)
  rw [degree] at divides
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · exact newRoot (minpoly.natDegree_eq_one_iff.mp one)
  · omega

end DyadicDescent
#print axioms DyadicDescent.cubic_new_root_dual_c6_ne

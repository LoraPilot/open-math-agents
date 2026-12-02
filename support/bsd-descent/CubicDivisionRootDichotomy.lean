import OddDivisionRoot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! In a cubic field, a new two-division root forces the entire rational
two-division polynomial to be irreducible. -/

namespace DyadicDescent
open Polynomial

theorem cubic_division_root_dichotomy (E : WeierstrassCurve ℚ)
    {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (degree : Module.finrank ℚ L = 3) (x : L) (root : aeval x E.Ψ₂Sq = 0) :
    x ∈ (algebraMap ℚ L).range ∨ Irreducible E.Ψ₂Sq := by
  have integral := IsIntegral.of_finite ℚ x
  have divides := minpoly.degree_dvd integral
  rw [degree] at divides
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp divides with one | three
  · exact Or.inl (minpoly.natDegree_eq_one_iff.mp one)
  · have deg := E.natDegree_Ψ₂Sq (by norm_num)
    have nz : E.Ψ₂Sq ≠ 0 := by intro h; simp [h] at deg
    have assoc := associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ x root) nz
      (by rw [deg,three])
    exact Or.inr (assoc.irreducible (minpoly.irreducible integral))

end DyadicDescent

#print axioms DyadicDescent.cubic_division_root_dichotomy

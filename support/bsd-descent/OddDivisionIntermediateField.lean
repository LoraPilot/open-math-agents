import OddDivisionRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace DyadicDescent
open Polynomial

/-- Realize the degree-one or cubic two-division field inside the algebraic closure
used for rational Galois cocycles. -/
theorem odd_two_division_intermediate_field (E : WeierstrassCurve ℚ) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      ∃ x : L, aeval x E.Ψ₂Sq = 0 := by
  obtain ⟨K, kField, kAlg, degree, x, root⟩ := odd_two_division_root E
  letI : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let j : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e := j.equivFieldRange
  refine ⟨j.fieldRange, ?_, e x, ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq]
    exact degree
  · rw [aeval_algHom_apply,root,map_zero]

end DyadicDescent
#print axioms DyadicDescent.odd_two_division_intermediate_field

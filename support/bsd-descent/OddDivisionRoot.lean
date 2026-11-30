import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.RingTheory.AdjoinRoot

namespace DyadicDescent
open Polynomial

/-- A field of degree one or three suffices to define a root of the
two-division polynomial. This allows odd-degree restriction before descent. -/
theorem odd_two_division_root (E : WeierstrassCurve ℚ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) ∧
      ∃ x : K, aeval x E.Ψ₂Sq = 0 := by
  classical
  by_cases h : ∃ x : ℚ, E.Ψ₂Sq.IsRoot x
  · obtain ⟨x,hx⟩ := h
    exact ⟨ℚ,inferInstance,inferInstance,Or.inl (by simp),x,by simpa using hx⟩
  · have deg := E.natDegree_Ψ₂Sq (by norm_num)
    let : Fact (Irreducible E.Ψ₂Sq) := ⟨irreducible_of_degree_le_three_of_not_isRoot
      (by simp [deg]) (fun x hx => h ⟨x,hx⟩)⟩
    exact ⟨AdjoinRoot E.Ψ₂Sq,inferInstance,inferInstance,
      Or.inr (finrank_quotient_span_eq_natDegree.trans deg),AdjoinRoot.root _,
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self⟩

end DyadicDescent
#print axioms DyadicDescent.odd_two_division_root

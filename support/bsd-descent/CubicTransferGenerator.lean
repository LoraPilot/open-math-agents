import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A lift of a nonidentity cubic automorphism generates the transfer quotient. -/
namespace DyadicDescent

theorem cubic_transfer_generator (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [L.fixingSubgroup.Normal] (degree : Module.finrank ℚ L = 3)
    (σ : L ≃ₐ[ℚ] L) (nonid : σ ≠ 1)
    (t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (base : ∀ x : L, t x = (σ x : AlgebraicClosure ℚ)) :
    Nat.card ((AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ⧸ L.fixingSubgroup) = 3 ∧
    ∀ q : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ⧸ L.fixingSubgroup,
      ∃ n : ℕ, (QuotientGroup.mk t)^n = q := by
  let : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  have card := (IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ) L).symm.trans degree
  refine ⟨card,fun q => ?_⟩
  have ne : (QuotientGroup.mk t : _ ⧸ L.fixingSubgroup) ≠ 1 := by
    intro eq
    have fix := (IntermediateField.mem_fixingSubgroup_iff L t).mp ((QuotientGroup.eq_one_iff _).mp eq)
    apply nonid
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((base x).symm.trans (fix x x.prop))
  exact mem_powers_of_prime_card (p := 3) card ne

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_generator

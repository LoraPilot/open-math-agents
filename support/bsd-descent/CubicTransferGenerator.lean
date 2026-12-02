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

theorem cubic_generator_of_degree (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3) :
    ∃ σ : L ≃ₐ[ℚ] L, σ ≠ 1 ∧ ∀ x, σ (σ (σ x)) = x := by
  let : IsGalois ℚ (AlgebraicClosure ℚ) := IsGalois.mk
  let : IsGalois ℚ L := (InfiniteGalois.normal_iff_isGalois L).mp normal
  have card := (IsGalois.card_aut_eq_finrank ℚ L).trans degree
  obtain trivial | nontrivial := subsingleton_or_nontrivial (L ≃ₐ[ℚ] L)
  · have one : Nat.card (L ≃ₐ[ℚ] L) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨trivial,⟨1⟩⟩
    omega
  obtain ⟨σ, nonid⟩ := exists_ne (1 : L ≃ₐ[ℚ] L)
  have cube : σ^3 = 1 := card ▸ (pow_card_eq_one' (x := σ))
  have period (x : L) : σ (σ (σ x)) = x := congrArg (fun f : L ≃ₐ[ℚ] L => f x) cube
  exact ⟨σ, nonid, period⟩

noncomputable def intermediateClosureEquiv (L : IntermediateField ℚ (AlgebraicClosure ℚ)) :
    AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure L := by
  letI : IsAlgClosure L (AlgebraicClosure ℚ) :=
    { isAlgClosed := inferInstance
      isAlgebraic := Algebra.IsAlgebraic.tower_top (K := ℚ) L }
  exact IsAlgClosure.equiv L _ _

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_generator
#print axioms DyadicDescent.cubic_generator_of_degree

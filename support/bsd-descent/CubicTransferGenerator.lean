import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! A lift of a nonidentity cubic automorphism generates the transfer quotient. -/
namespace DyadicDescent

variable {F : Type} [Field F] [CharZero F]

theorem cubic_transfer_generator (L : IntermediateField F (AlgebraicClosure F))
    [L.fixingSubgroup.Normal] (degree : Module.finrank F L = 3)
    (σ : L ≃ₐ[F] L) (nonid : σ ≠ 1)
    (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (base : ∀ x : L, t x = (σ x : AlgebraicClosure F)) :
    Nat.card ((AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup) = 3 ∧
    ∀ q : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup,
      ∃ n : ℕ, (QuotientGroup.mk t)^n = q := by
  let : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  have card := (IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure F) L).symm.trans degree
  refine ⟨card,fun q => ?_⟩
  have ne : (QuotientGroup.mk t : _ ⧸ L.fixingSubgroup) ≠ 1 := by
    intro eq
    have fix := (IntermediateField.mem_fixingSubgroup_iff L t).mp ((QuotientGroup.eq_one_iff _).mp eq)
    apply nonid
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((base x).symm.trans (fix x x.prop))
  exact mem_powers_of_prime_card (p := 3) card ne

theorem cubic_generator_of_degree (L : IntermediateField F (AlgebraicClosure F))
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (degree : Module.finrank F L = 3) :
    ∃ σ : L ≃ₐ[F] L, σ ≠ 1 ∧ ∀ x, σ (σ (σ x)) = x := by
  let : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  let : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp normal
  have card := (IsGalois.card_aut_eq_finrank F L).trans degree
  obtain trivial | nontrivial := subsingleton_or_nontrivial (L ≃ₐ[F] L)
  · have one : Nat.card (L ≃ₐ[F] L) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨trivial,⟨1⟩⟩
    omega
  obtain ⟨σ, nonid⟩ := exists_ne (1 : L ≃ₐ[F] L)
  have cube : σ^3 = 1 := card ▸ (pow_card_eq_one' (x := σ))
  have period (x : L) : σ (σ (σ x)) = x := congrArg (fun f : L ≃ₐ[F] L => f x) cube
  exact ⟨σ, nonid, period⟩

noncomputable def intermediateClosureEquiv (L : IntermediateField F (AlgebraicClosure F)) :
    AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L := by
  letI : IsAlgClosure L (AlgebraicClosure F) :=
    { isAlgClosed := inferInstance
      isAlgebraic := Algebra.IsAlgebraic.tower_top (K := F) L }
  exact IsAlgClosure.equiv L _ _

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_generator
#print axioms DyadicDescent.cubic_generator_of_degree

import CubicNormalCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! The sign character of the cubic coset action cuts out the quadratic resolvent. -/

namespace BSDDescent

theorem cubic_resolvent_subgroup {G : Type*} [Group G] (H : Subgroup G)
    (hc : H.index = 3) (hn : ¬ H.Normal) :
    ∃ D : Subgroup G, D.Normal ∧ H.normalCore ≤ D ∧ D.index = 2 ∧
      H.normalCore.relIndex D = 3 := by
  classical
  let : H.FiniteIndex := ⟨by omega⟩
  let := Fintype.ofFinite (G ⧸ H)
  have size : Nat.card (G ⧸ H) = 3 := hc
  let : Nontrivial (G ⧸ H) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [← Nat.card_eq_fintype_card,size]
    decide
  let f := MulAction.toPermHom G (G ⧸ H)
  have core := (cubic_normalCore_indices H hc hn).1
  have full : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_perm,size,show Nat.factorial 3 = 6 by decide]
    simpa [Subgroup.normalCore_eq_ker,Subgroup.index_ker,f] using core
  let D := (alternatingGroup (G ⧸ H)).comap f
  have di : D.index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ full,alternatingGroup.index_eq_two]
  have sub : H.normalCore ≤ D := by
    rw [Subgroup.normalCore_eq_ker]
    intro x hx
    change f x ∈ alternatingGroup (G ⧸ H)
    rw [show f x = 1 from hx]
    exact Subgroup.one_mem _
  have mul := Subgroup.relIndex_mul_index sub
  rw [di,core] at mul
  exact ⟨D,inferInstance,sub,di,by omega⟩

/-- A sextic Galois field containing a nonnormal cubic is cyclic cubic over
its quadratic resolvent. -/
theorem sextic_cyclic_over_resolvent {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (L : IntermediateField F M) (hc : Module.finrank F L = 3)
    (hn : ¬ L.fixingSubgroup.Normal) (hs : Module.finrank F M = 6) :
    ∃ Q : IntermediateField F M, Module.finrank F Q = 2 ∧
      Module.finrank Q M = 3 ∧ IsGalois Q M ∧ IsCyclic (M ≃ₐ[Q] M) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index] at hc
  obtain ⟨D, _, _, di, _⟩ := cubic_resolvent_subgroup _ hc hn
  let Q := IntermediateField.fixedField D
  have two : Module.finrank F Q = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
    exact di
  have mul := Module.finrank_mul_finrank F Q M
  rw [two, hs] at mul
  have three : Module.finrank Q M = 3 := by omega
  exact ⟨Q, two, three, inferInstance,
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank Q M).trans three)⟩

end BSDDescent

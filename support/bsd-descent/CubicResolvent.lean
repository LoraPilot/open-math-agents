import CubicNormalCore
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

end BSDDescent

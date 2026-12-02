import Mathlib.GroupTheory.IndexNormal
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

namespace BSDDescent

/-- The normal closure of a nonnormal cubic corresponds to a core of index six,
with relative index two inside the cubic stabilizer. -/
theorem cubic_normalCore_indices {G : Type*} [Group G] (H : Subgroup G)
    (hc : H.index = 3) (hn : ¬ H.Normal) :
    H.normalCore.index = 6 ∧ H.normalCore.relIndex H = 2 := by
  let : H.FiniteIndex := ⟨by omega⟩
  have hd : H.normalCore.index ∣ H.index.factorial := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  rw [hc] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 6) (show H.normalCore.index ∣ 6 from hd)
  have hm := Subgroup.relIndex_mul_index H.normalCore_le
  rw [hc] at hm
  have hp := Subgroup.FiniteIndex.index_ne_zero (H := H.normalCore)
  have he : H.normalCore.relIndex H ≠ 1 := by
    intro h
    have eq := le_antisymm H.normalCore_le (Subgroup.relIndex_eq_one.mp h)
    exact hn (eq ▸ H.normalCore_normal)
  omega

/-- Inside a finite Galois ambient field, the fixed field of the cubic
stabilizer's core has degree six over the base. -/
theorem cubic_core_fixedField_degree {F M : Type*} [Field F] [Field M]
    [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
    (L : IntermediateField F M) (hc : Module.finrank F L = 3)
    (hn : ¬ L.fixingSubgroup.Normal) :
    Module.finrank F (IntermediateField.fixedField L.fixingSubgroup.normalCore) = 6 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index] at hc ⊢
  rw [IntermediateField.fixingSubgroup_fixedField]
  exact (cubic_normalCore_indices _ hc hn).1

end BSDDescent

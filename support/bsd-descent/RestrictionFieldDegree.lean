import OpenRestrictionKernel
import Mathlib.FieldTheory.Galois.Infinite

/-! The finite restriction quotient as a degree ratio of fixed fields. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

private theorem finite_fixed_field (H : Subgroup G) (op : IsOpen (H : Set G)) :
    FiniteDimensional ℚ (IntermediateField.fixedField H) ∧
      Module.finrank ℚ (IntermediateField.fixedField H)=H.index := by
  let C : ClosedSubgroup G := ⟨H,H.isClosed_of_isOpen op⟩
  have eq : (IntermediateField.fixedField H).fixingSubgroup=H :=
    InfiniteGalois.fixingSubgroup_fixedField C
  constructor
  · apply (InfiniteGalois.isOpen_iff_finite _).mp
    rw [eq]
    exact op
  · exact (IntermediateField.finrank_eq_fixingSubgroup_index _ _).trans (congrArg Subgroup.index eq)

theorem restriction_field_degree (E : Affine ℚ) [E.IsElliptic] (m : ℕ)
    (c : G → X E) (cont : Continuous c)
    (f : torsionLevelKernel E m →* Multiplicative (X E)) (eq : ∀ k, (f k).toAdd=c k) :
    let K := torsionLevelKernel E m
    let H := f.ker.map K.subtype
    FiniteDimensional ℚ (IntermediateField.fixedField H) ∧
      IntermediateField.fixedField K ≤ IntermediateField.fixedField H ∧
      Module.finrank ℚ (IntermediateField.fixedField H) =
        f.ker.index * Module.finrank ℚ (IntermediateField.fixedField K) := by
  dsimp only
  obtain ⟨fin,deg⟩ := finite_fixed_field _ (restriction_kernel_isOpen E m c cont f eq)
  refine ⟨fin,IntermediateField.fixedField_le ?_,?_⟩
  · rintro _ ⟨k,_,rfl⟩; exact k.property
  · rw [deg,Subgroup.index_map_subtype,(finite_fixed_field _ (torsionLevelKernel_isOpen E m)).2]

end DyadicDescent
#print axioms DyadicDescent.restriction_field_degree

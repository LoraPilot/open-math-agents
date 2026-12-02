import AdicCosetShaWitness

namespace DyadicDescent
open scoped Topology
open Filter

/-- The fixing-subgroup identification used to transport upstairs cocycles is
continuous for the induced Krull topology. -/
theorem continuous_transfer_identification {F : Type} [Field F]
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L) :
    Continuous (L.fixingSubgroupEquiv.trans e.autCongr) := by
  let u := L.fixingSubgroupEquiv.trans e.autCongr
  apply continuous_of_continuousAt_one u
  rw [ContinuousAt,map_one]
  intro U hU
  obtain ⟨A,hA,hU⟩ := (krullTopology_mem_nhds_one_iff L (AlgebraicClosure L) U).mp hU
  let B := A.map e.symm.toAlgHom
  have : FiniteDimensional L B := (A.equivMap e.symm.toAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional F B := Module.Finite.trans L B
  let C := B.restrictScalars F
  have : FiniteDimensional F C := ‹FiniteDimensional F B›
  have openC := C.fixingSubgroup_isOpen.preimage
    (continuous_subtype_val : Continuous ((↑) : L.fixingSubgroup → _))
  apply Filter.mem_of_superset (openC.mem_nhds (x := 1) C.fixingSubgroup.one_mem)
  intro h hh
  apply hU
  apply (IntermediateField.mem_fixingSubgroup_iff A _).mpr
  intro x hx
  change e (h.val.toAlgHom (e.symm x)) = x
  have fix := (IntermediateField.mem_fixingSubgroup_iff C h.val).mp hh (e.symm x)
    (show e.symm x ∈ B from ⟨x,hx,rfl⟩)
  exact (congrArg e fix).trans (e.apply_symm_apply x)

end DyadicDescent
#print axioms DyadicDescent.continuous_transfer_identification

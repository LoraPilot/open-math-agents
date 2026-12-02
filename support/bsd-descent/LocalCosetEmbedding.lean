import RestrictionDescent
import Mathlib.FieldTheory.Galois.Infinite

namespace DyadicDescent

private noncomputable def localImage {F V : Type} [Field F] [Field V] (f : F →+* V) (s : Field.absoluteGaloisGroup V) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := Field.absoluteGaloisGroup.map f s
/-- At a local field the stabilizer of a global coset fixes exactly the
corresponding embedded copy of the intermediate field pointwise. -/
theorem local_coset_embedding {F V : Type} [Field F] [Field V] (f : F →+* V)
    (L : IntermediateField F (AlgebraicClosure F)) :
    ∃ j : AlgebraicClosure F →+* AlgebraicClosure V,
      (∀ r, j (algebraMap F _ r) = algebraMap V _ (f r)) ∧
      ∀ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (s : Field.absoluteGaloisGroup V),
        (QuotientGroup.mk (localImage f s * t) :
          (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup) = QuotientGroup.mk t ↔
          ∀ x : L, s.toAlgHom (j (t x)) = j (t x) := by
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding f
  refine ⟨j,hj,fun t s => ?_⟩
  let g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := Field.absoluteGaloisGroup.map f s
  change (QuotientGroup.mk (g*t) : _ ⧸ L.fixingSubgroup) = QuotientGroup.mk t ↔ _
  rw [eq_comm,QuotientGroup.eq,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    rw [←comm]
    apply congrArg j
    exact t.symm_apply_eq.mp (h x x.property)
  · intro h x hx
    apply t.symm_apply_eq.mpr
    apply j.injective
    exact (comm s (t x)).trans (h ⟨x,hx⟩)

/-- The stabilizer is the fixing subgroup of the field generated over the
local base by the conjugate global embedding. -/
theorem local_coset_compositum {F V : Type} [Field F] [Field V] (f : F →+* V)
    (L : IntermediateField F (AlgebraicClosure F)) :
    ∃ j : AlgebraicClosure F →+* AlgebraicClosure V,
      (∀ r, j (algebraMap F _ r) = algebraMap V _ (f r)) ∧
      ∀ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (s : Field.absoluteGaloisGroup V),
        (QuotientGroup.mk (localImage f s * t) : _ ⧸ L.fixingSubgroup) = QuotientGroup.mk t ↔
          s ∈ (IntermediateField.adjoin V (Set.range (fun x : L => j (t x)))).fixingSubgroup := by
  obtain ⟨j,hj,fix⟩ := local_coset_embedding f L
  refine ⟨j,hj,fun t s => ?_⟩
  rw [fix]
  erw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    refine IntermediateField.adjoin_induction V (p := fun y _ => s.toAlgHom y = y) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y,rfl⟩
      exact h y
    · exact s.toAlgHom.commutes
    · intro u v _ _ hu hv
      rw [map_add,hu,hv]
    · intro u _ hu
      rw [map_inv₀,hu]
    · intro u v _ _ hu hv
      rw [map_mul,hu,hv]
  · intro h x
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩)

end DyadicDescent
#print axioms DyadicDescent.local_coset_embedding
#print axioms DyadicDescent.local_coset_compositum

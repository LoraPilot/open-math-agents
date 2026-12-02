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

end DyadicDescent
#print axioms DyadicDescent.local_coset_embedding

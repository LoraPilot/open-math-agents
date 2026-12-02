import LocalCosetEmbedding
import CosetTransferCocycle

namespace DyadicDescent

/-- On the fixing subgroup of the local compositum the transfer factor is a
homomorphism, intertwined by the conjugate global embedding. -/
theorem local_coset_factor {F V : Type} [Field F] [Field V] (f : F →+* V)
    (L : IntermediateField F (AlgebraicClosure F))
    (q : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup)
    (j : AlgebraicClosure F →+* AlgebraicClosure V)
    (comm : ∀ (h : Field.absoluteGaloisGroup V) x,
      j ((Field.absoluteGaloisGroup.map f h).toAlgHom x) = h.toAlgHom (j x)) :
    let W := IntermediateField.adjoin V (Set.range (fun x : L => j (q.out x)))
    ∃ s : W.fixingSubgroup →* L.fixingSubgroup, ∀ h,
      s h = transferFactor L.fixingSubgroup (Field.absoluteGaloisGroup.map f h.val) q ∧
      ∀ x, j (q.out ((s h).val x)) = h.val.toAlgHom (j (q.out x)) := by
  intro W
  let r (h : W.fixingSubgroup) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
    Field.absoluteGaloisGroup.map f h.val
  have fixes (h : W.fixingSubgroup) : q.out⁻¹ * (r h * q.out) ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply q.out.injective
    change q.out (q.out.symm (r h (q.out x))) = q.out x
    rw [q.out.apply_symm_apply]
    apply j.injective
    exact (comm h.val _).trans ((IntermediateField.mem_fixingSubgroup_iff W _).mp h.prop _
      (IntermediateField.subset_adjoin _ _ ⟨⟨x,hx⟩,rfl⟩))
  have rone : r 1 = 1 := (Field.absoluteGaloisGroup.map f).map_one
  have rmul (a b : W.fixingSubgroup) : r (a*b) = r a * r b :=
    (Field.absoluteGaloisGroup.map f).map_mul _ _
  let s : W.fixingSubgroup →* L.fixingSubgroup :=
    { toFun := fun h => ⟨_,fixes h⟩
      map_one' := by apply Subtype.ext; change q.out⁻¹ * (r 1 * q.out) = 1; simp [rone]
      map_mul' := fun a b => by
        apply Subtype.ext
        change q.out⁻¹ * (r (a*b) * q.out) = (q.out⁻¹ * (r a * q.out)) * (q.out⁻¹ * (r b * q.out))
        rw [rmul]
        group }
  refine ⟨s,fun h => ⟨?_,fun x => ?_⟩⟩
  · have eq : r h • q = q := by
      conv_lhs => rw [← Quotient.out_eq q]
      conv_rhs => rw [← Quotient.out_eq q]
      exact (QuotientGroup.eq.mpr (fixes h)).symm
    apply Subtype.ext
    change _ = (r h • q).out⁻¹ * (r h * q.out)
    rw [eq]
    rfl
  · change j (q.out (q.out.symm (r h (q.out x)))) = _
    rw [q.out.apply_symm_apply]
    exact comm h.val _

end DyadicDescent
#print axioms DyadicDescent.local_coset_factor

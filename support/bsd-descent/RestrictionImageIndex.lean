import FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite

namespace DyadicDescent

/-- The range is the fixing subgroup for the embedding selected by the
commuting square. Its index is independent of that choice. -/
theorem restriction_range_index {K L : Type} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L]
    (j : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L)
    (res : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K)
    (comm : ∀ (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
      j ((res σ).toAlgHom x) = σ.toAlgHom (j x)) :
    res.range.index = Module.finrank K L := by
  let i := j.symm.toAlgHom.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  have ji (l : L) : j (i l) = algebraMap L _ l := j.apply_symm_apply _
  have eq : res.range = i.fieldRange.fixingSubgroup := by
    ext g
    refine Iff.trans ?_ (IntermediateField.mem_fixingSubgroup_iff i.fieldRange g).symm
    constructor
    · rintro ⟨σ,rfl⟩ x hx
      obtain ⟨l,hl⟩ := hx
      apply j.injective
      change j ((res σ).toAlgHom x) = j x
      have jx : j x = algebraMap L _ l := (congrArg j hl.symm).trans (ji l)
      exact (comm σ x).trans ((congrArg σ.toAlgHom jx).trans
        ((σ.toAlgHom.commutes l).trans jx.symm))
    · intro hg
      let h := (j.symm.trans (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)).trans j
      have fix (l : L) : h (algebraMap L _ l) = algebraMap L _ l := by
        rw [←ji l]
        change j (g.toAlgHom (j.symm (j (i l)))) = j (i l)
        rw [j.symm_apply_apply]
        exact congrArg j (hg (i l) ⟨l, rfl⟩)
      let σ : Field.absoluteGaloisGroup L := AlgEquiv.ofRingEquiv (f := h.toRingEquiv) fix
      refine ⟨σ,?_⟩
      apply AlgEquiv.ext
      intro x
      apply j.injective
      change j ((res σ).toAlgHom x) = j (g.toAlgHom x)
      rw [comm]
      change j (g.toAlgHom (j.symm (j x))) = j (g.toAlgHom x)
      rw [j.symm_apply_apply]
  exact (congrArg Subgroup.index eq).trans
    ((IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure K) i.fieldRange).symm.trans
      i.equivFieldRange.toLinearEquiv.finrank_eq.symm)

end DyadicDescent

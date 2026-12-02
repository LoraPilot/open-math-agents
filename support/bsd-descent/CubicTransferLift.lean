import CubicRestrictionLift
import Mathlib.FieldTheory.Galois.Infinite

/-! Compare the cubic closure lift with conjugation in the global transfer. -/
namespace DyadicDescent

theorem cubic_transfer_lift (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L]
    (e : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[ℚ] L) (period : ∀ x, σ (σ (σ x)) = x) :
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ t : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (∀ x : L, t x = (σ x : AlgebraicClosure ℚ)) ∧
      ∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h) := by
  intro u φ
  obtain ⟨j,_,base,comm,_,_⟩ := cubic_restriction_lift σ period
  let d := e.restrictScalars ℚ
  let t := (d.trans j).trans d.symm
  refine ⟨t,fun x => ?_,fun h k hk => ?_⟩
  · apply e.injective
    change e (e.symm (j (e (algebraMap L _ x)))) = e (algebraMap L _ (σ x))
    rw [e.apply_symm_apply,e.commutes,base,e.commutes]
  · apply AlgEquiv.ext
    intro x
    apply j.injective
    refine Eq.trans ?_ (comm (u h) x).symm
    have eq : t * k.val = h.val * t := by rw [hk]; group
    have val := congrArg (fun g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ =>
      e (g (e.symm x))) eq
    change e (e.symm (j (e (k.val (e.symm x))))) =
      e (h.val (e.symm (j (e (e.symm x))))) at val
    change j (e (k.val (e.symm x))) = e (h.val (e.symm (j x)))
    simpa only [e.apply_symm_apply] using val

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_lift

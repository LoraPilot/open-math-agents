import CubicRestrictionLift
import Mathlib.FieldTheory.Galois.Infinite

/-! Compare the cubic closure lift with conjugation in the global transfer. -/
namespace DyadicDescent

theorem automorphism_transfer_lift {F : Type} [Field F] [NumberField F] (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) :
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ x : L, t x = (σ x : AlgebraicClosure F)) ∧
      ∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h) := by
  intro u φ
  obtain ⟨b,base,comm⟩ := IsogenyFiber.restriction_embedding σ.toRingHom
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure L) := Algebra.IsAlgebraic.trans ℚ L _
  let j := AlgEquiv.ofBijective b.toRatAlgHom
    ((inferInstance : Algebra.IsAlgebraic ℚ (AlgebraicClosure L)).algHom_bijective₂
      b.toRatAlgHom (AlgHom.id ℚ _)).1
  let r := (e.toRingEquiv.trans j.toRingEquiv).trans e.symm.toRingEquiv
  have lift_base (x : L) : r (algebraMap L _ x) = algebraMap L _ (σ x) := by
    apply e.injective
    change e (e.symm (j (e (algebraMap L _ x)))) = e (algebraMap L _ (σ x))
    rw [e.apply_symm_apply,e.commutes,e.commutes]
    exact base x
  have fixes (x : F) : r (algebraMap F _ x) = algebraMap F _ x := by
    simpa only [σ.commutes, ← IsScalarTower.algebraMap_apply F L (AlgebraicClosure F)]
      using lift_base (algebraMap F L x)
  let t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := { r with commutes' := fixes }
  refine ⟨t,lift_base,fun h k hk => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply j.injective
  refine Eq.trans ?_ (comm (u h) x).symm
  have eq : t * k.val = h.val * t := by rw [hk]; group
  have val := congrArg (fun g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F =>
    e (g (e.symm x))) eq
  change e (e.symm (j (e (k.val (e.symm x))))) =
    e (h.val (e.symm (j (e (e.symm x))))) at val
  change j (e (k.val (e.symm x))) = e (h.val (e.symm (j x)))
  simpa only [e.apply_symm_apply] using val

theorem cubic_transfer_lift {F : Type} [Field F] [NumberField F] (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) (_period : ∀ x, σ (σ (σ x)) = x) :
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ x : L, t x = (σ x : AlgebraicClosure F)) ∧
      ∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h) :=
  automorphism_transfer_lift L e σ

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_lift

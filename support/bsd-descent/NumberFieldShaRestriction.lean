import AbsoluteOddRestriction
import OddCoefficientEquiv
import BaseChangeShaHom

/-! Restriction on Sha for a rational curve over a number field. -/

namespace DyadicDescent
open CategoryTheory TopRep WeierstrassCurve ContRepresentation

theorem exists_numberField_coefficient_equiv {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [CharZero K]
    [Algebra F K] [FiniteDimensional F K] :
    ∃ e : E.galoisRepresentation ≃+ (E.baseChange K).galoisRepresentation, ∀ s P,
      e (E.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map (algebraMap F K) s) P) =
        (E.baseChange K).galoisRepresentation.ρ s (e P) := by
  obtain ⟨j,hj⟩ := absolute_restriction_equiv (K := F) (L := K)
  exact restricted_geometric_points_equiv E K j hj

noncomputable def numberFieldCoefficientHom {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [CharZero K]
    [Algebra F K] [FiniteDimensional F K] :
    res (Field.absoluteGaloisGroup.map (algebraMap F K)).toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).galoisRepresentation := by
  let X := res (Field.absoluteGaloisGroup.map (algebraMap F K)).toMonoidHom E.galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  let h := exists_numberField_coefficient_equiv E K
  let cl : X →L[ℤ] (E.baseChange K).galoisRepresentation :=
    ⟨h.choose.toAddMonoidHom.toIntLinearMap, continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (show X.ρ →ⁱL _ from { toContinuousLinearMap := cl, isIntertwining' := ?_ })
  intro g
  ext P
  exact h.choose_spec g P

noncomputable def numberFieldShaRestriction {F : Type} [Field F] [NumberField F] (E : Affine F)
    (K : Type) [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K] :
    E.tateShafarevich →+ (E.baseChange K).tateShafarevich :=
  baseChangeShaHom E (numberFieldCoefficientHom E K)

end DyadicDescent
#print axioms DyadicDescent.numberFieldShaRestriction

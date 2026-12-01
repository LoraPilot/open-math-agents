import CubicPointTransport
import InnerRestrictionClass

/-! Cubic transport on first cohomology of a rational elliptic curve. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve ContRepresentation

theorem cubic_cohomology_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let X := (E.baseChange K).galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ f : res φ.toMonoidHom X ⟶ X, let T := (ContinuousCohomology.map φ f 1).hom
      ∀ x, T (T (T x)) = x := by
  intro X φ
  obtain ⟨p,a,comm,cube,inner⟩ := cubic_point_transport E σ period
  let Y := res φ.toMonoidHom X
  have : DiscreteTopology Y := ⟨rfl⟩
  let cl : Y →L[ℤ] X := ⟨p.toIntLinearMap, continuous_of_discreteTopology⟩
  let f : Y ⟶ X := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (show Y.ρ →ⁱL X.ρ from {
      toContinuousLinearMap := cl
      isIntertwining' := fun g => by
        ext P
        exact comm g P })
  refine ⟨f,fun x => ?_⟩
  let f₂ := (resFunctor φ.toMonoidHom).map f ≫ f
  let f₃ := (resFunctor φ.toMonoidHom).map f₂ ≫ f
  have e₂ := ContinuousCohomology.map_comp φ φ f f 1
  have e₃ := ContinuousCohomology.map_comp (X := X) (φ.comp φ) φ f₂ f 1
  have id₃ := DescentPrincipal.inner_restriction_class X ((φ.comp φ).comp φ) f₃ a inner cube x
  change (ContinuousCohomology.map ((φ.comp φ).comp φ) ((resFunctor φ.toMonoidHom).map f₂ ≫ f) 1).hom x = x at id₃
  erw [e₃, e₂] at id₃
  exact id₃

end DyadicDescent
#print axioms DyadicDescent.cubic_cohomology_transport

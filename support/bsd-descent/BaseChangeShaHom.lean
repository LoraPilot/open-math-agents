import RestrictedShaMembership
import RelativeCompletionPlaces
import ShaMorphism

namespace DyadicDescent
open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve

private abbrev G (K : Type) [Field K] := Field.absoluteGaloisGroup K
variable {K : Type} [Field K]
private theorem restriction_zero {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X Y : TopRep.{0} ℤ (G K)} (f : X ⟶ Y) (φ : H →ₜ* G K) (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map φ (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map φ (𝟙 _) 1).hom
      ((ContinuousCohomology.map (ContinuousMonoidHom.id (G K)) f 1).hom x) = 0 := by
  let g := (resFunctor (φ : H →* G K)).map f
  have h₁ := ContinuousCohomology.map_comp (ContinuousMonoidHom.id (G K)) φ f (𝟙 _) 1
  have h₂ := ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H) (X := X) (𝟙 _) g 1
  have h : ContinuousCohomology.map (ContinuousMonoidHom.id (G K)) f 1 ≫
        ContinuousCohomology.map φ (𝟙 _) 1 =
      ContinuousCohomology.map φ (X := X) (𝟙 _) 1 ≫
        ContinuousCohomology.map (ContinuousMonoidHom.id H) g 1 := by
    rw [← h₁,← h₂]
    congr 1
  exact (ConcreteCategory.congr_hom h x).trans (by
    change (ContinuousCohomology.map (ContinuousMonoidHom.id H) g 1).hom
      ((ContinuousCohomology.map φ (𝟙 _) 1).hom x) = 0
    rw [hx,map_zero])

/-- The absolute restriction followed by coefficient transport on the base-changed
curve, with membership in its registered Sha checked at every place. -/
noncomputable def baseChangeShaHom {F : Type} [Field F] [NumberField F] (E : Affine F) [NumberField K] [Algebra F K]
    (f : res (Field.absoluteGaloisGroup.map (algebraMap F K)).toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).galoisRepresentation) :
    E.tateShafarevich →+ (E.baseChange K).tateShafarevich := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap F K)
  let r := (ContinuousCohomology.map φ (X := E.galoisRepresentation) (𝟙 _) 1).hom.toAddMonoidHom
  let u := (ContinuousCohomology.map (X := res φ.toMonoidHom E.galoisRepresentation) (Y := (E.baseChange K).galoisRepresentation) (ContinuousMonoidHom.id (G K)) f 1).hom.toAddMonoidHom
  refine ((u.comp r).comp E.tateShafarevich.subtype).codRestrict _ (fun S => ?_)
  obtain ⟨z,hz⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation S.val
  have loc := relative_restricted_class_locally_trivial F K E z (hz.symm ▸ S.property)
  dsimp only at loc
  rw [hz] at loc
  constructor
  all_goals
    apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro v
    apply restriction_zero
  · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp loc.1 v
  · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp loc.2 v

end DyadicDescent
#print axioms DyadicDescent.baseChangeShaHom

import KernelLift

namespace IsogenyFiber

open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve.Affine

variable {K : Type} [Field K]
private abbrev G (K : Type) [Field K] := Field.absoluteGaloisGroup K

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

/-- The map on registered Sha induced by a morphism of geometric point representations. -/
noncomputable def shaMorphism [NumberField K] {E F : WeierstrassCurve.Affine K}
    (f : E.galoisRepresentation ⟶ F.galoisRepresentation) :
    E.tateShafarevich →+ F.tateShafarevich :=
  ((ContinuousCohomology.map (ContinuousMonoidHom.id (G K)) f 1).hom.toAddMonoidHom.comp
    E.tateShafarevich.subtype).codRestrict F.tateShafarevich (fun S => by
      constructor
      all_goals
        apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
        intro v
        apply restriction_zero
      · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.property.1 v
      · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.property.2 v)

end IsogenyFiber

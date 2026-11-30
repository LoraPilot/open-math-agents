import IsogenyKernel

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

/-- A surjective geometric map permits comparison of Sha kernels via cocycle representatives. -/
theorem sha_kernel_le_of_geometric [NumberField K] {E F D : WeierstrassCurve.Affine K}
    (f : E.galoisRepresentation ⟶ F.galoisRepresentation)
    (h : E.galoisRepresentation ⟶ D.galoisRepresentation)
    (surj : Function.Surjective f.hom) (ker : ∀ P, f.hom P = 0 → h.hom P = 0) :
    (shaMorphism f).ker ≤ (shaMorphism h).ker := by
  intro S kill
  let i := ContinuousMonoidHom.id (G K)
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation S.val
  have zero : π _ 1 (cocyclesMap i f 1 z) = 0 := by
    apply (ConcreteCategory.congr_hom (π_map i f 1) z).symm.trans
    change (ContinuousCohomology.map i f 1).hom (π _ 1 z) = 0
    rw [rep]
    exact congrArg (fun x : F.tateShafarevich => x.val) kill
  obtain ⟨Q,principal⟩ := DescentPrincipal.inhom_of_π_eq_zero _ zero
  obtain ⟨P,rfl⟩ := surj Q
  obtain ⟨w,eq,adj⟩ := subtract_principal E z P
  apply Subtype.ext
  change (ContinuousCohomology.map i h 1).hom S.val = 0
  rw [←rep,←eq]
  apply (ConcreteCategory.congr_hom (π_map i h 1) w).trans
  apply DescentPrincipal.π_eq_zero_of_inhom _ 0
  intro g
  rw [map_zero,sub_zero]
  apply (inhom_map h w g).trans
  apply ker
  have p := (inhom_map f z g).symm.trans (principal g)
  have intertwine := DFunLike.congr_fun (f.hom.isIntertwining' g) P
  rw [adj,map_sub,map_sub]
  change f.hom (DescentPrincipal.inhom _ z g) - (f.hom (E.galoisRepresentation.ρ g P) - f.hom P) = 0
  rw [show f.hom (E.galoisRepresentation.ρ g P) = F.galoisRepresentation.ρ g (f.hom P) from intertwine]
  exact sub_eq_zero.mpr p

end IsogenyFiber
#print axioms IsogenyFiber.sha_kernel_le_of_geometric

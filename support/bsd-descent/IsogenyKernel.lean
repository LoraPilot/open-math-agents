import NativeIsogeny

namespace IsogenyFiber
open scoped Classical
open CategoryTheory TopRep ContRepresentation ContinuousCohomology WeierstrassCurve.Affine
private abbrev G := Field.absoluteGaloisGroup ℚ

noncomputable def isogenyMorphism (a : ℚ) (ha : a ≠ 0) :
    (curve a).galoisRepresentation ⟶ (curve (-4*a)).galoisRepresentation := by
  let X := (curve a).galoisRepresentation
  let Y := (curve (-4*a)).galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  let lin : X →ₗ[ℤ] Y := (geometricHom a ha).toIntLinearMap
  let cl : X →L[ℤ] Y := ⟨lin,continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ G) (show X.ρ →ⁱL Y.ρ from { toContinuousLinearMap := cl, isIntertwining' := ?_ })
  intro g; ext P
  exact geometric_equivariant a ha g P

noncomputable def isogenyH1 (a : ℚ) (ha : a ≠ 0) :=
  ContinuousCohomology.map (X := (curve a).galoisRepresentation) (Y := (curve (-4*a)).galoisRepresentation) (ContinuousMonoidHom.id G) (isogenyMorphism a ha) 1

theorem inhom_map {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : TopRep.{0} ℤ G} (f : X ⟶ Y) (z : cocycles X 1) (g : G) :
    DescentPrincipal.inhom Y (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) g =
      f.hom (DescentPrincipal.inhom X z g) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (ContinuousMonoidHom.id G) f) 1) z
  unfold DescentPrincipal.inhom
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at h
  rw [h]; rfl

theorem native_isogeny_kernel_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (ha : -(b : ℚ)/4 ≠ 0) (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (inKernel : (isogenyH1 _ ha).hom S.val = 0) : S = 0 := by
  let a := -(b : ℚ)/4
  let E := curve a
  let X := E.galoisRepresentation
  let Y := (curve (-4*a)).galoisRepresentation
  let f : X ⟶ Y := isogenyMorphism a ha
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective X S.val
  have hz : π Y 1 (cocyclesMap (ContinuousMonoidHom.id G) f 1 z) = 0 := by
    have h := ConcreteCategory.congr_hom (π_map (ContinuousMonoidHom.id G) f 1) z
    change (isogenyH1 a ha).hom (π X 1 z) = π Y 1 _ at h
    exact h.symm.trans ((congrArg (isogenyH1 a ha).hom rep).trans inKernel)
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ hz
  have T : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0 := by
    have eq : E.baseChange (AlgebraicClosure ℚ) = curve (a : AlgebraicClosure ℚ) := by
      ext <;> simp [E,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [eq]; exact smooth _ (by exact_mod_cast (show a ≠ 0 from ha)) ((on_curve _ _ _).mpr (by ring))
  apply sha_isogeny_kernel_zero p hp b hb S z rep T (geometricHom a ha) (geometric_surjective a ha)
    (fun P => (geometric_kernel a ha T P).mp) (fun g => Point.map (W' := curve (-4*a)) g.toAlgHom)
    (geometric_equivariant a ha)
  refine ⟨Q,fun g => ?_⟩
  exact (inhom_map f z g).symm.trans (hQ g)

end IsogenyFiber
#print axioms IsogenyFiber.native_isogeny_kernel_zero

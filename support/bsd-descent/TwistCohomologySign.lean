import CubicFixedWitness

/-! A coefficient map reversing conjugation carries the same sign on first cohomology. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep DescentPrincipal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem transported_inhom {X Y : TopRep.{0} ℤ G} (φ : G →ₜ* G)
    (f : res φ.toMonoidHom X ⟶ Y) (z : cocycles X 1) (g : G) :
    inhom Y (cocyclesMap φ f 1 z) g = f.hom (inhom X z (φ g)) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  change ((homogeneousCochains Y).iCycles 1 (cocyclesMap φ f 1 z)).1 1 g = _
  rw [h]
  change f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ g)) = _
  rw [map_one]
  rfl

private theorem project_map {X Y : TopRep.{0} ℤ G} (φ : G →ₜ* G)
    (f : res φ.toMonoidHom X ⟶ Y) (z : cocycles X 1) :
    (ContinuousCohomology.map φ f 1).hom (π X 1 z) = π Y 1 (cocyclesMap φ f 1 z) :=
  ConcreteCategory.congr_hom (π_map φ f 1) z

theorem twist_cohomology_sign {X Y : TopRep.{0} ℤ G} (φ : G →ₜ* G)
    (a : res φ.toMonoidHom X ⟶ X) (b : res φ.toMonoidHom Y ⟶ Y)
    (c : res (ContinuousMonoidHom.id G).toMonoidHom X ⟶ Y)
    (sign : ∀ P : X, b.hom (c.hom P) = -c.hom (a.hom P))
    (x : continuousCohomology 1 X) :
    let C := (ContinuousCohomology.map (ContinuousMonoidHom.id G) c 1).hom
    (ContinuousCohomology.map φ b 1).hom (C x) =
      -C ((ContinuousCohomology.map φ a 1).hom x) := by
  obtain ⟨z,rfl⟩ := π_one_surjective X x
  dsimp only
  rw [project_map,project_map,project_map,project_map,eq_neg_iff_add_eq_zero,← map_add]
  apply π_eq_zero_of_inhom _ 0
  intro g
  simp only [map_zero,sub_zero]
  have add (l r : cocycles Y 1) : inhom Y (l+r) g = inhom Y l g + inhom Y r g := by
    unfold inhom
    rw [map_add]
    rfl
  rw [add,transported_inhom,transported_inhom,transported_inhom,transported_inhom]
  change b.hom (c.hom _) + c.hom (a.hom _) = 0
  rw [sign]
  exact neg_add_cancel (c.hom (a.hom (inhom X z (φ g))))

end DyadicDescent
#print axioms DyadicDescent.twist_cohomology_sign

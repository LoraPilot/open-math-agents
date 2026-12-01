import IsogenyKernel

/-! A change of Galois lift by inner conjugation fixes registered first cohomology. -/
namespace DescentPrincipal
open CategoryTheory TopRep ContinuousCohomology

set_option maxHeartbeats 800000 in
theorem inner_restriction_class {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{0} ℤ G) (φ : G →ₜ* G) (f : res φ.toMonoidHom X ⟶ X) (a : G)
    (conj : ∀ g, a * φ g = g * a) (coeff : ∀ P : X, f.hom P = X.ρ a P)
    (x : continuousCohomology 1 X) :
    (ContinuousCohomology.map φ f 1).hom x = x := by
  obtain ⟨z,rfl⟩ := π_one_surjective X x
  let u := cocyclesMap φ f 1 z
  have eq (g : G) : inhom X u g = X.ρ a (inhom X z (φ g)) := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (cochainsMap φ f) 1) z
    unfold inhom
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    change ((homogeneousCochains X).iCycles 1 (cocyclesMap φ f 1 z)).1 1 g = _
    rw [h]
    change f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ g)) = _
    rw [map_one]
    exact coeff _
  have zero : π X 1 (u-z) = 0 := by
    apply π_eq_zero_of_inhom _ (inhom X z a)
    intro g
    have h := (inhom_mul z a (φ g)).symm.trans
      ((congrArg (inhom X z) (conj g)).trans (inhom_mul z g a))
    have sub : inhom X (u-z) g = inhom X u g - inhom X z g := by
      unfold inhom
      rw [map_sub]
      rfl
    rw [sub,eq]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm, add_left_comm, add_assoc] using h
  rw [map_sub,sub_eq_zero] at zero
  exact (ConcreteCategory.congr_hom (π_map φ f 1) z).trans zero

end DescentPrincipal
#print axioms DescentPrincipal.inner_restriction_class

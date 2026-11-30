import PrincipalCocycle

namespace DescentPrincipal
open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology

/-- A closed cochain lifts to the registered cycles object. -/
private theorem lift_closed {k : Type*} [Ring k] [TopologicalSpace k]
    (D : CochainComplex (TopModuleCat k) ℕ) (i : ℕ) (s : D.X i)
    (hs : D.d i (i+1) s = 0) : ∃ z : D.cycles i, D.iCycles i z = s := by
  let e := IsLimit.conePointUniqueUpToIso (D.cyclesIsKernel i (i+1) (by simp))
    (TopModuleCat.isLimitKer (D.d i (i+1)))
  let v : TopModuleCat.ker (D.d i (i+1)) := ⟨s,hs⟩
  refine ⟨e.inv v,?_⟩
  have he : e.hom ≫ TopModuleCat.kerι (D.d i (i+1)) = D.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  apply (ConcreteCategory.congr_hom he (e.inv v)).symm.trans
  rw [ConcreteCategory.comp_apply]
  have back : e.hom (e.inv v) = v := by
    rw [← ConcreteCategory.comp_apply,e.inv_hom_id,ConcreteCategory.id_apply]
  rw [back]
  rfl

theorem exists_inhom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{0} ℤ G) [IsTopologicalAddGroup X]
    (f : G → X) (hf : Continuous f)
    (law : ∀ g h, f (g*h)=f g+X.ρ g (f h)) :
    ∃ z : cocycles X 1, ∀ g, inhom X z g = f g := by
  let F : C(G,X) := ⟨f,hf⟩
  let s : C(G,C(G,X)) := ⟨fun g => F - ContinuousMap.const G (f g),
    continuous_const.sub (ContinuousMap.continuous_const'.comp hf)⟩
  let c : (homogeneousCochains X).X 1 := by
    refine ⟨s,?_⟩
    intro g
    ext x y
    change X.ρ g (f (g⁻¹*y) - f (g⁻¹*x)) = f y - f x
    rw [map_sub]
    have hy := law g (g⁻¹*y)
    have hx := law g (g⁻¹*x)
    rw [mul_inv_cancel_left] at hy hx
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hy,hx]; abel)
  have closed : (homogeneousCochains X).d 1 2 c = 0 := by
    apply Subtype.ext
    ext x y z
    rw [d₁_apply]
    change f z-f y-(f z-f x-(f y-f x))=0
    abel
  obtain ⟨z,hz⟩ := lift_closed _ 1 c closed
  refine ⟨z,fun g => ?_⟩
  unfold inhom
  rw [hz]
  change f g-f 1=f g
  have h := law 1 1
  simp at h
  simp [h]

end DescentPrincipal
#print axioms DescentPrincipal.exists_inhom

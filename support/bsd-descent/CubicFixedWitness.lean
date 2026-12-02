import CubicShaTransport

/-! Coboundary witnesses for fixed classes of the cubic Sha action. -/

namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve DescentPrincipal

/-- A fixed point of the registered transport supplies one correction point
for the whole conjugated cocycle. -/
theorem fixed_transport_witness {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{0} ℤ G) (φ : G →ₜ* G) (f : res φ.toMonoidHom X ⟶ X)
    (z : cocycles X 1) (fixed : (ContinuousCohomology.map φ f 1).hom (π X 1 z) = π X 1 z) :
    ∃ P : X, ∀ g, f.hom (inhom X z (φ g)) - inhom X z g = X.ρ g P - P := by
  let w := cocyclesMap φ f 1 z
  have zero : π X 1 (w-z) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (ConcreteCategory.congr_hom (π_map φ f 1) z).symm.trans fixed
  obtain ⟨P,hP⟩ := inhom_of_π_eq_zero _ zero
  refine ⟨P,fun g => ?_⟩
  have eq : inhom X w g = f.hom (inhom X z (φ g)) := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    change ((homogeneousCochains X).iCycles 1 (cocyclesMap φ f 1 z)).1 1 g = _
    rw [h]
    change f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ g)) = _
    rw [map_one]
    rfl
  rw [←eq,←hP g]
  unfold inhom
  rw [map_sub]
  rfl

/-- The order-three action on Sha has an explicit principal correction for
each representative of every fixed class. -/
theorem cubic_sha_fixed_witness (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let D := E.baseChange K
    let X := D.galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom X ⟶ X) (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      (∀ x, T (T (T x)) = x) ∧ ∀ x, T x = x → ∀ z : cocycles X 1, π X 1 z = x.val →
        ∃ P : X, ∀ g, f.hom (inhom X z (φ g)) - inhom X z g = X.ρ g P - P := by
  intro D X φ
  obtain ⟨f,T,compat,third⟩ := cubic_sha_transport E σ period
  refine ⟨f,T,compat,third,fun x hx z hz => fixed_transport_witness X φ f z ?_⟩
  rw [hz,←compat,hx]

end DyadicDescent
#print axioms DyadicDescent.cubic_sha_fixed_witness

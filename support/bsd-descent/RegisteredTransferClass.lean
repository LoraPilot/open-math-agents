import TransferOrbitWitness
import InhomogeneousLift

namespace DyadicDescent
open CategoryTheory ContinuousCohomology DescentPrincipal

/-- The finite coset sum admits a representative in registered continuous H¹. -/
theorem exists_transfer_representative {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep.{0} ℤ G) [IsTopologicalAddGroup X]
    [DistribMulAction G X] [ContinuousSMul G X] (act : ∀ (g : G) (x : X), g • x = X.ρ g x)
    (H : Subgroup G) [Fintype (G ⧸ H)] (ho : IsOpen (H : Set G))
    (c : H → X) (hc : Continuous c) (cross : ∀ g h : H, c (g*h) = c g + g.val • c h) :
    ∃ z : cocycles X 1, ∀ g, inhom X z g = cosetTransfer H c g := by
  obtain ⟨C,law,formula⟩ := coset_transfer_cocycle H c cross
  apply exists_inhom X _ (continuous_cosetTransfer H ho hc)
  intro g h
  have eq : C = cosetTransfer H c := funext formula
  simpa only [eq,act] using law g h

/-- The registered transfer class is independent of the chosen cocycles
representing a source class and of the chosen lifts of their coset sums. -/
theorem transfer_class_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (x : X), g • x = X.ρ g x)
    (H : Subgroup G) [Fintype (G ⧸ H)] (b c : H → X) (P : X)
    (diff : ∀ h : H, b h - c h = h.val • P - P) (u v : cocycles X 1)
    (hu : ∀ g, inhom X u g = cosetTransfer H b g)
    (hv : ∀ g, inhom X v g = cosetTransfer H c g) : π X 1 u = π X 1 v := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply π_eq_zero_of_inhom _ (∑ q : G ⧸ H, q.out • P)
  intro g
  have sub : inhom X (u-v) g = inhom X u g - inhom X v g := by
    unfold inhom
    rw [map_sub]
    rfl
  rw [sub,hu,hv,←act]
  exact coset_transfer_change H c b P diff g

/-- Local coset witnesses kill the restriction of the registered transfer class,
including when the local Galois homomorphism has a kernel. -/
theorem transfer_local_restriction_zero {G J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (x : X), g • x = X.ρ g x)
    (H : Subgroup G) [Fintype (G ⧸ H)] (c : H → X)
    (cross : ∀ g h : H, c (g*h) = c g + g.val • c h) (φ : J →ₜ* G)
    (loc : ∀ q : G ⧸ H, ∃ P : X, ∀ j : J, φ j • q = q →
      c (transferFactor H (φ j) q) = (transferFactor H (φ j) q).val • P - P)
    (z : cocycles X 1) (rep : ∀ g, inhom X z g = cosetTransfer H c g) :
    (ContinuousCohomology.map φ (𝟙 _) 1).hom (π X 1 z) = 0 := by
  obtain ⟨B,hB⟩ := coset_transfer_local_principal H φ.toMonoidHom.range c cross (by
    intro q
    obtain ⟨P,hP⟩ := loc q
    refine ⟨P,fun g fix => ?_⟩
    obtain ⟨j,hj⟩ := g.property
    change φ j = g.val at hj
    simpa only [hj] using hP j (hj.symm ▸ fix))
  rw [map_π]
  apply π_eq_zero_of_inhom (X := TopRep.res φ.toMonoidHom X) _ B
  intro j
  apply (inhom_cocyclesMap φ z j).trans
  apply (rep (φ j)).trans
  exact (hB ⟨φ j,⟨j,rfl⟩⟩).trans (congrArg (· - B) (act (φ j) B))

end DyadicDescent
#print axioms DyadicDescent.exists_transfer_representative
#print axioms DyadicDescent.transfer_class_eq
#print axioms DyadicDescent.transfer_local_restriction_zero

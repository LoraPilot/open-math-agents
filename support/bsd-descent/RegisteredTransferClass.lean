import CosetTransferCocycle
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
  change _ = _ + X.ρ g _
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

end DyadicDescent
#print axioms DyadicDescent.exists_transfer_representative
#print axioms DyadicDescent.transfer_class_eq

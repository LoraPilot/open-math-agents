import RegisteredTransferClass

namespace DyadicDescent
open ContinuousCohomology DescentPrincipal

/-- Doubling on H¹ survives transfer even for independently chosen cocycles
at adjacent levels of the tower. -/
theorem transfer_doubling {G J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (P : X), g • P = X.ρ g P)
    (H : Subgroup G) [Fintype (G ⧸ H)] (u : H →* J)
    (Y : TopRep.{0} ℤ J) (b : Y →+ X)
    (transport : ∀ h P, b (Y.ρ (u h) P) = h.val • b P)
    (z w : cocycles Y 1) (double : π Y 1 z = 2 • π Y 1 w)
    (Z W : cocycles X 1)
    (hz : ∀ g, inhom X Z g = cosetTransfer H (fun h => b (inhom Y z (u h))) g)
    (hw : ∀ g, inhom X W g = cosetTransfer H (fun h => b (inhom Y w (u h))) g) :
    π X 1 Z = 2 • π X 1 W := by
  have zero : π Y 1 (z - 2 • w) = 0 := by rw [map_sub,map_nsmul,double,sub_self]
  obtain ⟨P,hP⟩ := inhom_of_π_eq_zero _ zero
  rw [← map_nsmul]
  apply transfer_class_eq X act H _ (fun h => 2 • b (inhom Y w (u h))) (b P) _ Z (2 • W) hz
  · intro g
    have mul : inhom X (2 • W) g = 2 • inhom X W g := by
      unfold inhom
      rw [map_nsmul]; rfl
    rw [mul,hw]
    simp only [cosetTransfer,two_nsmul,smul_add,Finset.sum_add_distrib]
  · intro h
    have diff : inhom Y (z - 2 • w) (u h) = inhom Y z (u h) - 2 • inhom Y w (u h) := by
      unfold inhom
      rw [map_sub,map_nsmul]; rfl
    have eq := congrArg b (diff.symm.trans (hP (u h)))
    simpa only [map_sub,map_nsmul,transport] using eq

end DyadicDescent
#print axioms DyadicDescent.transfer_doubling

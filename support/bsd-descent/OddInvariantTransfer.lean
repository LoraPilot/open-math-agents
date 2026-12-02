import NormalTransferTrace
import RegisteredTransferClass

namespace DyadicDescent
open ContinuousCohomology DescentPrincipal

/-- An odd-index normal transfer detects a nonprincipal invariant class
of order two, even when its chosen cocycle is invariant only up to coboundary. -/
theorem odd_invariant_transfer_ne_zero {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (P : X), g • P = X.ρ g P)
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)] (odd : Odd (Fintype.card (G ⧸ H)))
    (c : H → X)
    (inv : ∀ q : G ⧸ H, ∃ P : X, ∀ h : H, q.out •
      c ⟨q.out⁻¹ * h.val * q.out,hn.conj_mem' _ h.property _⟩ - c h = h.val • P - P)
    (two : ∃ T : X, ∀ h : H, 2 • c h = h.val • T - T)
    (nonzero : ¬ ∃ P : X, ∀ h : H, c h = h.val • P - P)
    (y : cocycles X 1) (rep : ∀ g, inhom X y g = cosetTransfer H c g) :
    π X 1 y ≠ 0 := by
  intro zero
  obtain ⟨P,hP⟩ := inhom_of_π_eq_zero y zero
  obtain ⟨B,hB⟩ := normal_transfer_invariant H c inv
  obtain ⟨T,hT⟩ := two
  obtain ⟨k,hk⟩ := odd
  apply nonzero
  refine ⟨P - B - k • T,fun h => ?_⟩
  have tr := (rep h.val).symm.trans ((hP h.val).trans (congrArg (· - P) (act h.val P).symm))
  have eq := hB h
  rw [tr,hk,add_nsmul,one_nsmul,mul_comm 2 k,mul_smul,hT] at eq
  simp only [smul_sub,smul_comm h.val k] at *
  abel_nf at *
  grind

/-- Detect an invariant bottom class using its order and nonvanishing in the
registered upstairs H¹, after identifying the subgroup and geometric points. -/
theorem registered_odd_transfer_ne_zero {G J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (P : X), g • P = X.ρ g P)
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)] (odd : Odd (Fintype.card (G ⧸ H)))
    (Y : TopRep.{0} ℤ J) (u : H ≃* J) (b : Y ≃+ X)
    (transport : ∀ h P, b (Y.ρ (u h) P) = h.val • b P)
    (z : cocycles Y 1) (nz : π Y 1 z ≠ 0) (two : 2 • π Y 1 z = 0) :
    let c (h : H) := b (inhom Y z (u h))
    (∀ q : G ⧸ H, ∃ P : X, ∀ h : H, q.out •
      c ⟨q.out⁻¹ * h.val * q.out,hn.conj_mem' _ h.property _⟩ - c h = h.val • P - P) →
    ∀ y : cocycles X 1, (∀ g, inhom X y g = cosetTransfer H c g) → π X 1 y ≠ 0 := by
  intro c inv y rep
  apply odd_invariant_transfer_ne_zero X act H odd c inv _ _ y rep
  · obtain ⟨T,hT⟩ := inhom_of_π_eq_zero (2 • z) ((map_nsmul _ _ _).trans two)
    refine ⟨b T,fun h => ?_⟩
    have mul : inhom Y (2 • z) (u h) = 2 • inhom Y z (u h) := by
      unfold inhom
      rw [map_nsmul]; rfl
    exact (map_nsmul b _ _).symm.trans ((congrArg b (mul.symm.trans (hT (u h)))).trans
      ((map_sub b _ _).trans (congrArg (· - b T) (transport h T))))
  · rintro ⟨P,hP⟩
    apply nz
    apply π_eq_zero_of_inhom z (b.symm P)
    intro j
    obtain ⟨h,rfl⟩ := u.surjective j
    apply b.injective
    rw [map_sub,transport,b.apply_symm_apply]
    exact hP h

end DyadicDescent
#print axioms DyadicDescent.odd_invariant_transfer_ne_zero
#print axioms DyadicDescent.registered_odd_transfer_ne_zero

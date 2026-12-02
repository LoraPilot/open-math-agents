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

end DyadicDescent
#print axioms DyadicDescent.odd_invariant_transfer_ne_zero

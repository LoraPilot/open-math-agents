import OddInvariantTransfer
import CyclicTransferInvariant
import CubicFixedWitness

/-! Detect the transfer of a fixed two-torsion class using a compatible cyclic lift. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep DescentPrincipal

theorem fixed_cyclic_transfer_ne_zero {G J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (P : X), g • P = X.ρ g P)
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)] (odd : Odd (Fintype.card (G ⧸ H)))
    (Y : TopRep.{0} ℤ J) (u : H ≃* J) (b : Y ≃+ X)
    (hb : ∀ h P, b (Y.ρ (u h) P) = h.val • b P)
    (t : G) (gen : ∀ q : G ⧸ H, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
    (φ : J →ₜ* J) (f : res φ.toMonoidHom Y ⟶ Y)
    (conj : ∀ h k : H, k.val = t⁻¹*h.val*t → u k = φ (u h))
    (bf : ∀ P : Y, b (f.hom P) = t • b P)
    (z : cocycles Y 1) (nz : π Y 1 z ≠ 0) (two : 2 • π Y 1 z = 0)
    (fixed : (ContinuousCohomology.map φ f 1).hom (π Y 1 z) = π Y 1 z) :
    let c (h : H) := b (inhom Y z (u h))
    ∀ y : cocycles X 1, (∀ g, inhom X y g = cosetTransfer H c g) → π X 1 y ≠ 0 := by
  intro c
  apply registered_odd_transfer_ne_zero X act H odd Y u b hb z nz two
  refine cyclic_transfer_invariant H c ?_ t gen ?_
  · intro h k
    simp only [c,map_mul,inhom_mul,map_add,hb]
  · obtain ⟨P,hP⟩ := fixed_transport_witness Y φ f z fixed
    refine ⟨b P,fun h => ?_⟩
    let k : H := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
    change t • b (inhom Y z (u k)) - b (inhom Y z (u h)) = _
    rw [conj h k rfl,←bf,←map_sub,hP,map_sub,hb]

end DyadicDescent
#print axioms DyadicDescent.fixed_cyclic_transfer_ne_zero

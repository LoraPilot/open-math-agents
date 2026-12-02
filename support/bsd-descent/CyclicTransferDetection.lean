import FixedCyclicTransfer

/-! Detect transfer at a higher level when the index kills the tower bottom. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep DescentPrincipal

theorem fixed_cyclic_transfer_detects_multiple {G J : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (X : TopRep.{0} ℤ G) [DistribMulAction G X]
    (act : ∀ (g : G) (P : X), g • P = X.ρ g P)
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)]
    (Y : TopRep.{0} ℤ J) (u : H ≃* J) (b : Y ≃+ X)
    (hb : ∀ h P, b (Y.ρ (u h) P) = h.val • b P)
    (t : G) (gen : ∀ q : G ⧸ H, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
    (φ : J →ₜ* J) (f : res φ.toMonoidHom Y ⟶ Y)
    (conj : ∀ h k : H, k.val = t⁻¹*h.val*t → u k = φ (u h))
    (bf : ∀ P : Y, b (f.hom P) = t • b P)
    (z : cocycles Y 1) (nz : Fintype.card (G ⧸ H) • π Y 1 z ≠ 0)
    (fixed : (ContinuousCohomology.map φ f 1).hom (π Y 1 z) = π Y 1 z) :
    let c (h : H) := b (inhom Y z (u h))
    ∀ y : cocycles X 1, (∀ g, inhom X y g = cosetTransfer H c g) → π X 1 y ≠ 0 := by
  intro c y rep zero
  have inv : ∀ q : G ⧸ H, ∃ P : X, ∀ h : H, q.out •
      c ⟨q.out⁻¹ * h.val * q.out,hn.conj_mem' _ h.property _⟩ - c h = h.val • P - P := by
    refine cyclic_transfer_invariant H c ?_ t gen ?_
    · intro h k
      simp only [c,map_mul,inhom_mul,map_add,hb]
    · obtain ⟨P,hP⟩ := fixed_transport_witness Y φ f z fixed
      refine ⟨b P,fun h => ?_⟩
      let k : H := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
      change t • b (inhom Y z (u k)) - b (inhom Y z (u h)) = _
      rw [conj h k rfl,←bf,←map_sub,hP,map_sub,hb]
  obtain ⟨B,hB⟩ := normal_transfer_invariant H c inv
  obtain ⟨P,hP⟩ := inhom_of_π_eq_zero y zero
  apply nz
  rw [← map_nsmul]
  apply π_eq_zero_of_inhom _ (b.symm (P-B))
  intro j
  obtain ⟨h,rfl⟩ := u.surjective j
  have mul : inhom Y (Fintype.card (G ⧸ H) • z) (u h) =
      Fintype.card (G ⧸ H) • inhom Y z (u h) := by
    unfold inhom
    rw [map_nsmul]
    rfl
  apply b.injective
  rw [mul,map_nsmul,map_sub,hb,b.apply_symm_apply,smul_sub]
  have tr := (rep h.val).symm.trans ((hP h.val).trans (congrArg (· - P) (act h.val P).symm))
  have eq := hB h
  rw [tr] at eq
  change Fintype.card (G ⧸ H) • c h = _
  calc
    _ = (h.val • P - P) - ((h.val • P - P) - Fintype.card (G ⧸ H) • c h) := by abel
    _ = _ := by rw [eq]; abel

end DyadicDescent
#print axioms DyadicDescent.fixed_cyclic_transfer_detects_multiple

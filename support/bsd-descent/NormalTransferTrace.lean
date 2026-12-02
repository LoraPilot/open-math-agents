import CosetTransferCocycle

namespace DyadicDescent
open scoped BigOperators

/-- On a normal subgroup the restriction of transfer sums conjugate cochains. -/
theorem normal_transfer_trace {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)] (c : H → A) (h : H) :
    cosetTransfer H c h.val = ∑ q : G ⧸ H, q.out •
      c ⟨q.out⁻¹ * h.val * q.out, hn.conj_mem' _ h.property _⟩ := by
  apply Finset.sum_congr rfl
  intro q _
  have fix : h.val • q = q := by
    change QuotientGroup.mk h.val * q = q
    rw [(QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
  simp only [fix]
  congr 2
  apply Subtype.ext
  simp [transferFactor,fix,mul_assoc]

/-- For an invariant cohomology class the difference from the index multiple
is the principal cocycle witnessed by the sum of the conjugacy corrections. -/
theorem normal_transfer_invariant {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [hn : H.Normal] [Fintype (G ⧸ H)] (c : H → A)
    (inv : ∀ q : G ⧸ H, ∃ P : A, ∀ h : H, q.out •
      c ⟨q.out⁻¹ * h.val * q.out,hn.conj_mem' _ h.property _⟩ - c h = h.val • P - P) :
    ∃ B : A, ∀ h : H, cosetTransfer H c h.val - Fintype.card (G ⧸ H) • c h = h.val • B - B := by
  classical
  choose P hp using inv
  refine ⟨∑ q, P q, fun h => ?_⟩
  rw [normal_transfer_trace]
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun q _ => hp q h)
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Finset.smul_sum,
    normal_transfer_trace] using eq

/-- Transfer after restriction differs from multiplication by the index by
the coboundary of the sum of the cocycle values on coset representatives. -/
theorem transfer_after_restriction {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [Fintype (G ⧸ H)] (c : G → A)
    (cross : ∀ g h, c (g*h) = c g + g • c h) (g : G) :
    let B := ∑ q : G ⧸ H, c q.out
    cosetTransfer H (fun h => c h.val) g - Fintype.card (G ⧸ H) • c g = g • B - B := by
  intro B
  have term (q : G ⧸ H) : (g • q).out • c (transferFactor H g q).val =
      c g + g • c q.out - c (g • q).out := by
    have eq := cross (g • q).out (transferFactor H g q).val
    rw [show (g • q).out * (transferFactor H g q).val = g*q.out by simp [transferFactor],
      cross] at eq
    exact eq_sub_of_add_eq' eq.symm
  unfold cosetTransfer
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.smul_sum]
  have perm := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) (fun q => c q.out)
  change ∑ q : G ⧸ H, c (g • q).out = B at perm
  rw [perm]
  abel

end DyadicDescent
#print axioms DyadicDescent.normal_transfer_invariant
#print axioms DyadicDescent.transfer_after_restriction

import TowerSelmerIndex

/-! A finite-depth obstruction using explicit Mordell–Weil cosets. -/
namespace DyadicDescent
variable {K : Type} [Field K] [NumberField K]
open WeierstrassCurve

private theorem dyadic_preimage (E : Affine K) [E.IsElliptic] (P : E.galoisRepresentation)
    (n : ℕ) : ∃ Q : E.galoisRepresentation, (2^n : ℕ) • Q = P := by
  induction n with
  | zero => exact ⟨P,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨Q,hQ⟩ := geometric_half E R
    exact ⟨Q,by rw [pow_succ,mul_smul,two_nsmul,hQ,hR]⟩

theorem dyadic_kernel_card_of_distinct_cosets (E : Affine K) [E.IsElliptic] (n b : ℕ)
    (P : Fin b → E.galoisRepresentation)
    (fixed : ∀ i g, E.galoisRepresentation.ρ g (P i) = P i)
    (distinct : ∀ i j, (∃ R : E.galoisRepresentation,
      (∀ g, E.galoisRepresentation.ρ g R = R) ∧ (2^(n+1) : ℕ) • R = P i - P j) → i = j)
    : b ≤ Nat.card (selmerAtToSha E (2^(n+1))).ker := by
  let : Finite ((nsmulAddMonoidHom (α := selmerCocycles E) (2^(n+1))).ker) :=
    Set.finite_coe_iff.mpr (finite_selmer_level E (n+1))
  let : Finite (SelmerAt E (2^(n+1))) := Quotient.finite _
  let m := 2^(n+1)
  choose Q mul using fun i => dyadic_preimage E (P i) (n+1)
  choose a val zero using fun i => exists_kummer_representative_at E m (Q i)
    (by intro g; change E.galoisRepresentation.ρ g ((2^(n+1) : ℕ) • Q i) = (2^(n+1) : ℕ) • Q i; rw [mul,fixed])
  let f := selmerAtToSha E m
  let k (i : Fin b) : f.ker := ⟨QuotientAddGroup.mk (a i),zero i⟩
  have inj : Function.Injective k := by
    intro i j h
    obtain ⟨R,hR,eq⟩ := (kummer_classes_equal_at_iff E m _ _ _ _ (val i) (val j)).mp
      (congrArg (fun z : f.ker => z.val) h)
    exact distinct i j ⟨R,hR,by simpa only [m,nsmul_sub,mul] using eq⟩
  simpa using Nat.card_le_card_of_injective k inj

theorem no_tower_of_rational_dyadic_cosets (E : Affine K) [E.IsElliptic] (n b : ℕ)
    (P : Fin b → E.galoisRepresentation)
    (fixed : ∀ i g, E.galoisRepresentation.ρ g (P i) = P i)
    (distinct : ∀ i j, (∃ R : E.galoisRepresentation,
      (∀ g, E.galoisRepresentation.ρ g R = R) ∧ (2^(n+1) : ℕ) • R = P i - P j) → i = j)
    (small : Nat.card (SelmerAt E (2^(n+1))) < b * 2^(n+1)) :
    ¬ ∃ s : ℕ → E.tateShafarevich, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ i, 2 • s (i+1) = s i := by
  let : Finite ((nsmulAddMonoidHom (α := selmerCocycles E) (2^(n+1))).ker) :=
    Set.finite_coe_iff.mpr (finite_selmer_level E (n+1))
  let : Finite (SelmerAt E (2^(n+1))) := Quotient.finite _
  have lower := dyadic_kernel_card_of_distinct_cosets E n b P fixed distinct
  rintro ⟨s,nz,two,step⟩
  have divides := rational_tower_selmer_index E s nz two step n
  exact small.not_ge ((Nat.mul_le_mul_right _ lower).trans (Nat.le_of_dvd Nat.card_pos divides))

end DyadicDescent
#print axioms DyadicDescent.no_tower_of_rational_dyadic_cosets

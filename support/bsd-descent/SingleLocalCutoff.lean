import LocalTowerSplitting

/-! A single Kummer representative splits over a finite torsion level at an odd place. -/

namespace DyadicDescent

theorem local_division_finite_cutoff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (action : A →+ A) (i : B →+ A) (fixed : ∀ P, action (i P) = i P)
    (U : AddSubgroup B) [U.FiniteIndex] (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q = P)
    (n : ℕ) (Q : A) (P : B) (division : (2^n : ℕ) • Q = i P)
    (fixT : ∀ T : A, (2^(n+U.index.factorization 2) : ℕ) • T = 0 → action T = T) :
    action Q = Q := by
  let d := U.index.factorization 2
  have nonzero := AddSubgroup.FiniteIndex.index_ne_zero (H := U)
  let u := U.index / 2^d
  have index_eq : 2^d * u = U.index := Nat.ordProj_mul_ordCompl_eq_self _ _
  have coprime : Nat.Coprime 2 u := Nat.coprime_ordCompl Nat.prime_two nonzero
  have div (k : ℕ) (V : U) : ∃ R : U, (2^k : ℕ) • R = V := by
    induction k generalizing V with
    | zero => exact ⟨V,by simp⟩
    | succ k ih =>
      obtain ⟨W,hW⟩ := ih V
      obtain ⟨R,hR⟩ := half W
      exact ⟨R,by rw [pow_succ,mul_smul,hR,hW]⟩
  obtain ⟨R,hR⟩ := div (n+d) ⟨U.index • P,U.nsmul_index_mem P⟩
  have kill : (2^(n+d) : ℕ) • (u • Q-i R.val) = 0 := by
    rw [nsmul_sub, sub_eq_zero, ← map_nsmul, show (2^(n+d) : ℕ) • R.val = U.index • P from congrArg Subtype.val hR,
      map_nsmul, ← division, ← mul_smul, ← mul_smul, ← index_eq, pow_add]
    congr 1 <;> ring
  have hu := fixT _ kill
  rw [map_sub,map_nsmul,fixed] at hu
  have hQ : (2^n : ℕ) • (action Q - Q) = 0 := by
    rw [nsmul_sub, ← map_nsmul,division,fixed,sub_self]
  have hodd : u • (action Q-Q) = 0 := by rw [nsmul_sub,sub_eq_zero]; exact sub_left_inj.mp hu
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hodd)
  have cop : Nat.Coprime (2^n) u := coprime.pow_left n
  have one : addOrderOf (action Q - Q) = 1 := Nat.dvd_one.mp (cop.gcd_eq_one ▸ dvd)
  exact sub_eq_zero.mp (by simpa [one] using addOrderOf_nsmul_eq_zero (action Q - Q))

end DyadicDescent
#print axioms DyadicDescent.local_division_finite_cutoff

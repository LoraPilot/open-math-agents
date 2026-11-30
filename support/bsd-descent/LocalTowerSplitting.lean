import TowerKummer
import Mathlib.GroupTheory.Index

/-! Restriction of a compatible local Kummer tower over the dyadic torsion
field. The finite-index hypothesis applies to the local point group. -/

namespace DyadicDescent

/-- Abstract local argument, also applicable after embedding the global
geometric points in the geometric points over a completion. -/
theorem local_tower_finite_cutoff {A : Type*} [AddCommGroup A] (action : A →+ A)
    {B : Type*} [AddCommGroup B] (i : B →+ A) (fixL : ∀ P, action (i P)=i P)
    (U : AddSubgroup B) [U.FiniteIndex] (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P)
    (c : ℕ → A) (step : ∀ n, 2 • c (n+1)=c n)
    (localPts : ∀ n, ∃ Q : A, (2^(n+1) : ℕ) • Q ∈ i.range ∧ c n=action Q-Q) (n : ℕ)
    (fixT : ∀ T : A, (2^(n+U.index.factorization 2+1) : ℕ) • T=0 → action T=T) :
    c n=0 := by
  let d := U.index.factorization 2
  let m := n+d
  have div (m : ℕ) (P : U) : ∃ R : U, (2^m : ℕ) • R=P := by
    induction m with
    | zero => exact ⟨P,by simp⟩
    | succ m ih =>
      obtain ⟨R,hR⟩ := ih
      obtain ⟨S,hS⟩ := half R
      exact ⟨S,by rw [pow_succ,mul_smul,hS,hR]⟩
  have bounded : U.index • c m=0 := by
    obtain ⟨Q,⟨P,hP⟩,eq⟩ := localPts m
    obtain ⟨R,hR⟩ := div (m+1) ⟨U.index • P,U.nsmul_index_mem P⟩
    let r : A := i R.val
    have hr : (2^(m+1) : ℕ) • r=U.index • ((2^(m+1) : ℕ) • Q) :=
      by simpa only [r,AddSubgroup.coe_nsmul,map_nsmul,hP] using congrArg (fun s : U => i s.val) hR
    have hT : (2^(m+1) : ℕ) • (U.index • Q-r)=0 := by rw [nsmul_sub,hr,smul_comm,sub_self]
    have h := fixT _ hT
    change action (U.index • Q-i R.val)=U.index • Q-i R.val at h
    rw [map_sub,map_nsmul,fixL R.val] at h
    rw [eq,nsmul_sub,sub_eq_zero]
    exact sub_left_inj.mp h
  have tors : (2^(m+1) : ℕ) • c m=0 := by
    obtain ⟨Q,⟨P,hP⟩,eq⟩ := localPts m
    rw [eq,nsmul_sub,← map_nsmul,← hP,fixL,sub_self]
  have down (n d : ℕ) : (2^d : ℕ) • c (n+d)=c n := by
    induction d with
    | zero => simp
    | succ d ih => rw [pow_succ,mul_smul,← Nat.add_assoc,step,ih]
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
  have hd : 2^k ∣ U.index := hk ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr bounded
  have kd : k ≤ d := (Nat.prime_two.pow_dvd_iff_le_factorization
    (AddSubgroup.FiniteIndex.index_ne_zero (H := U))).mp hd
  rw [← down n d]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hk ▸ pow_dvd_pow 2 kd)

/-- Abstract local argument, also applicable after embedding the global
geometric points in the geometric points over a completion. -/
theorem local_tower_vanishes {A : Type*} [AddCommGroup A] (action : A →+ A)
    (fixT : ∀ n (T : A), (2^(n+1) : ℕ) • T=0 → action T=T)
    {B : Type*} [AddCommGroup B] (i : B →+ A) (fixL : ∀ P, action (i P)=i P)
    (U : AddSubgroup B) [U.FiniteIndex] (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P)
    (c : ℕ → A) (step : ∀ n, 2 • c (n+1)=c n)
    (localPts : ∀ n, ∃ Q : A, (2^(n+1) : ℕ) • Q ∈ i.range ∧ c n=action Q-Q) :
    ∀ n, c n=0 := by
  exact fun n => local_tower_finite_cutoff action i fixL U half c step localPts n (fixT _)

end DyadicDescent
#print axioms DyadicDescent.local_tower_vanishes
#print axioms DyadicDescent.local_tower_finite_cutoff

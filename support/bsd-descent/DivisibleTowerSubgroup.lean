import TowerSplitting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.GCD

/-! The levels of a dyadic tower generate a subgroup divisible by every
positive integer. This places the entire tower in the divisible kernel
of the Cassels–Tate pairing. -/
namespace TowerSplitting

theorem tower_subgroup_divisible {A : Type*} [AddCommGroup A] (s : ℕ → A)
    (nz : s 0 ≠ 0) (two : 2 • s 0 = 0) (step : ∀ n, 2 • s (n+1) = s n) :
    let H := AddSubgroup.closure (Set.range s)
    ∀ m : ℕ, m ≠ 0 → ∀ x : H, ∃ y : H, m • y = x := by
  intro H m hm
  let f := nsmulAddMonoidHom (α := A) m
  have generators (j : ℕ) : s j ∈ H := AddSubgroup.subset_closure ⟨j,rfl⟩
  have down (j k : ℕ) : (2^k : ℕ) • s (j+k) = s j := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_smul,show 2 • s (j+(k+1)) = s (j+k) from step _,ih]
  have sub : H ≤ H.map f := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    let d := m.factorization 2
    let u := m / 2^d
    have fac : 2^d*u = m := Nat.ordProj_mul_ordCompl_eq_self _ _
    let q := 2^(j+d+1)
    have cop : Nat.Coprime u q := ((Nat.coprime_ordCompl Nat.prime_two hm).symm).pow_right _
    have bez := Nat.gcd_eq_gcd_ab u q
    rw [cop.gcd_eq_one] at bez
    let P := s (j+d)
    have kill : (q : ℤ) • P = 0 := by
      rw [natCast_zsmul]
      change (2^(j+d+1) : ℕ) • s (j+d) = 0
      rw [←level_order s nz two step (j+d),addOrderOf_nsmul_eq_zero]
    have oddDiv : u • (u.gcdA q • P) = P := by
      have h := congrArg (fun t : ℤ => t • P) bez
      simp only [Nat.cast_one,one_smul,add_smul,mul_comm (q : ℤ) _,mul_smul,kill,smul_zero,add_zero,natCast_zsmul] at h
      exact h.symm
    refine ⟨u.gcdA q • P,H.zsmul_mem (generators _) _,?_⟩
    change m • (u.gcdA q • P) = s j
    rw [←fac,mul_smul,oddDiv]
    exact down j d
  intro x
  obtain ⟨y,hy,eq⟩ := sub x.property
  exact ⟨⟨y,hy⟩,Subtype.ext eq⟩


theorem tower_iff_divisible_two_torsion {A : Type*} [AddCommGroup A] :
    (∃ s : ℕ → A, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, 2 • s (n+1) = s n) ↔
      ∃ H : AddSubgroup A, (∀ m : ℕ, m ≠ 0 → ∀ x : H, ∃ y : H, m • y = x) ∧
        ∃ x : H, x ≠ 0 ∧ (2 : ℕ) • x = 0 := by
  constructor
  · rintro ⟨s,nz,two,step⟩
    refine ⟨AddSubgroup.closure (Set.range s),tower_subgroup_divisible s nz two step,
      ⟨s 0,AddSubgroup.subset_closure ⟨0,rfl⟩⟩,fun h => nz (congrArg Subtype.val h),Subtype.ext two⟩
  · rintro ⟨H,div,x,nz,two⟩
    let s : ℕ → H := Nat.rec x (fun _ y => (div 2 two_ne_zero y).choose)
    exact ⟨fun n => (s n).val,fun h => nz (Subtype.ext h),congrArg Subtype.val two,
      fun n => congrArg Subtype.val (div 2 two_ne_zero (s n)).choose_spec⟩

end TowerSplitting
#print axioms TowerSplitting.tower_subgroup_divisible
#print axioms TowerSplitting.tower_iff_divisible_two_torsion

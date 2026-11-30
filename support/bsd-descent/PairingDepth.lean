import Mathlib.Algebra.Module.NatInt

/-! Finite dyadic pairing witnesses give an explicit stabilization level for
the torsion subgroups. The existence of witnesses is an arithmetic input. -/

namespace DyadicDescent

theorem pairing_stabilizes_dyadic_torsion {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B →+ C) (d : ℕ)
    (detect : ∀ x : A, 2 • x = 0 → x ≠ 0 →
      ∃ y : B, (2^d : ℕ) • y = 0 ∧ p x y ≠ 0)
    (n : ℕ) (hn : d ≤ n) (a : A) :
    (2^(n+1) : ℕ) • a = 0 ↔ (2^n : ℕ) • a = 0 := by
  have step : (2^(n+1) : ℕ) • a = 2 • ((2^n : ℕ) • a) := by
    rw [pow_succ', mul_smul]
  rw [step]
  constructor
  · intro h
    by_contra nz
    obtain ⟨y,hy,nonzero⟩ := detect _ h nz
    have kill : (2^n : ℕ) • y = 0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_comm, pow_add, mul_smul, hy, smul_zero]
    apply nonzero
    simpa [map_nsmul] using congrArg (p a) kill
  · intro h
    rw [h, smul_zero]

end DyadicDescent
#print axioms DyadicDescent.pairing_stabilizes_dyadic_torsion

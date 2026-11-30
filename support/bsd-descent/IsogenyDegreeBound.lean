import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Parity

/-! Only the dyadic valuation of the degree contributes to the stabilization
loss when dual maps compose to multiplication by the degree. -/

namespace DyadicDescent

theorem stabilization_shift_of_degree {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (e u : ℕ) (odd : Odd u)
    (comp : ∀ x, g (f x) = (2^e*u) • x) (n : ℕ)
    (stop : ∀ y : B, (2^(n+1) : ℕ) • y = 0 → (2^n : ℕ) • y = 0)
    (x : A) (kill : (2^(n+e+1) : ℕ) • x = 0) : (2^(n+e) : ℕ) • x = 0 := by
  have descend (k : ℕ) (y : B) (h : (2^(n+k) : ℕ) • y = 0) : (2^n : ℕ) • y = 0 := by
    induction k generalizing y with
    | zero => simpa using h
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ, mul_smul] at h
      apply stop
      simpa only [pow_succ, mul_smul] using ih (2 • y) h
  have h := congrArg g (descend (e+1) (f x) (by rw [← map_nsmul, ← Nat.add_assoc, kill, map_zero]))
  simp only [map_nsmul, comp, map_zero, ← mul_smul] at h
  have mult : u • ((2^(n+e) : ℕ) • x) = 0 := by
    simpa only [← mul_smul, pow_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have two : 2 • ((2^(n+e) : ℕ) • x) = 0 := by simpa only [pow_succ', mul_smul] using kill
  obtain ⟨k,rfl⟩ := odd
  simpa only [Nat.mul_comm 2 k, add_smul, mul_smul, two, smul_zero, one_smul, zero_add] using mult

end DyadicDescent
#print axioms DyadicDescent.stabilization_shift_of_degree

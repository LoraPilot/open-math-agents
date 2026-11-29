import Mathlib.GroupTheory.OrderOfElement

namespace TowerSplitting

theorem level_order {A : Type*} [AddCommGroup A] (x : ℕ → A)
    (h0 : x 0 ≠ 0) (h2 : 2 • x 0 = 0)
    (step : ∀ n, 2 • x (n+1) = x n) (n : ℕ) :
    addOrderOf (x n) = 2 ^ (n+1) := by
  have down (k : ℕ) : (2 ^ k : ℕ) • x k = x 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, step, ih]
  apply addOrderOf_eq_prime_pow
  · rwa [down]
  · rw [pow_succ', mul_smul, down, h2]

theorem splitting_degree {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (x : ℕ → A) (h0 : x 0 ≠ 0) (h2 : 2 • x 0 = 0)
    (step : ∀ n, 2 • x (n+1) = x n) (n d : ℕ)
    (res : A →+ B) (cor : B →+ A) (rc : ∀ a, cor (res a) = d • a)
    (split : res (x n) = 0) : 2 ^ (n+1) ∣ d := by
  rw [← level_order x h0 h2 step n, addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [← rc, split, map_zero]

end TowerSplitting
#print axioms TowerSplitting.splitting_degree

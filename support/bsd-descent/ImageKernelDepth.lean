import UnequalKernelDepths

/-! Fixed-depth tests for the two-primary exponent on a pointed descent model. -/

namespace DyadicDescent

/-- At fixed depth the dual test need only examine lifts in the forward image.
With this restriction the two tests are necessary as well as sufficient. -/
theorem sha_exponent_iff_image_kernel_tests {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (n : ℕ) :
    let A := (descentModel a b).tateShafarevich
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    (∀ x : A, ∀ k : ℕ, (2^k : ℕ) • x = 0 → (2^n : ℕ) • x = 0) ↔
      (∀ x : A, f ((2^n : ℕ) • x) = 0 → (2^n : ℕ) • x = 0) ∧
      (∀ x : A, g (f ((2^n : ℕ) • x)) = 0 → f ((2^n : ℕ) • x) = 0) := by
  intro A f g
  have double (x : A) : g (f ((2^n : ℕ) • x)) = (2^(n+1) : ℕ) • x := by
    rw [descent_dual_after_forward, ← mul_smul, pow_succ']
  constructor
  · intro bound
    constructor
    · intro x hx
      apply bound x (n+1)
      rw [← double, hx, map_zero]
    · intro x hx
      rw [bound x (n+1) ((double x).symm.trans hx), map_zero]
  · rintro ⟨forward, dual⟩ x k
    induction k generalizing x with
    | zero => intro h; simp at h; simp [h]
    | succ k ih =>
      intro h
      apply forward
      apply dual
      rw [double, pow_succ, mul_smul]
      exact ih (2 • x) (by rwa [← mul_smul, ← pow_succ])

end DyadicDescent

#print axioms DyadicDescent.sha_exponent_iff_image_kernel_tests

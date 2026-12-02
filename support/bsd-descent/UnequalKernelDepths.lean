import GeneralIsogenySha

/-! Independent finite-depth tests on the forward and dual kernels bound the
exponent of the full two-primary Sha on the source. -/
namespace DyadicDescent

theorem sha_exponent_of_kernel_depths {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (m n : ℕ) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    (∀ x : f.ker, (∃ w, (2^m : ℕ) • w = x.val) → x.val = 0) →
    (∀ y : g.ker, (∃ w, (2^n : ℕ) • w = y.val) → y.val = 0) →
    ∀ x : (descentModel a b).tateShafarevich, ∀ k : ℕ, (2^k : ℕ) • x = 0 →
      (2^(max m n) : ℕ) • x = 0 := by
  intro f g forward dual
  let N := max m n
  have lower (x : (descentModel a b).tateShafarevich) (j : ℕ) (hj : j ≤ N) :
      ∃ w, (2^j : ℕ) • w = (2^N : ℕ) • x := by
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨(2^t : ℕ) • x,by rw [←mul_smul,←pow_add,←ht]⟩
  have stop (x : (descentModel a b).tateShafarevich) (two : 2 • ((2^N : ℕ) • x) = 0) :
      (2^N : ℕ) • x = 0 := by
    let y := (2^N : ℕ) • x
    have ker : g (f y) = 0 := (descent_dual_after_forward a b hb hd y).trans two
    have fy : f y = 0 := dual ⟨_,ker⟩ (by
      obtain ⟨w,hw⟩ := lower x n (le_max_right ..)
      exact ⟨f w,(map_nsmul f _ _).symm.trans (congrArg f hw)⟩)
    exact forward ⟨y,fy⟩ (lower x m (le_max_left ..))
  intro x k
  induction k generalizing x with
  | zero => intro h; simp at h; simp [h]
  | succ k ih =>
    intro h
    have killed : (2^k : ℕ) • (2 • x) = 0 := by rwa [←mul_smul,←pow_succ]
    exact stop x (by rw [smul_comm]; exact ih _ killed)

end DyadicDescent
#print axioms DyadicDescent.sha_exponent_of_kernel_depths

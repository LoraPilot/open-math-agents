import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Module.NatInt

namespace DyadicDescent

theorem finite_target_kills_bottom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite B] (f : A →+ B) (x : ℕ → A) (hzero : 2 • x 0 = 0)
    (hstep : ∀ n, 2 • x (n + 1) = x n) : f (x 0) = 0 := by
  let y := fun n => f (x n)
  have step (n : ℕ) : 2 • y (n + 1) = y n := by
    simpa [y] using congrArg f (hstep n)
  have bot : 2 • y 0 = 0 := by simpa [y] using congrArg f hzero
  have descend (k n : ℕ) : (2 ^ k : ℕ) • y (n + k) = y n := by
    induction k with
    | zero => simp
    | succ k ih => simpa only [pow_succ, mul_smul, Nat.add_succ, step] using
                     (show (2 ^ k : ℕ) • (2 • y (n + k + 1)) = y n by rw [step, ih])
  have collision (i j : ℕ) (hlt : i < j) (he : y i = y j) : y 0 = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have eq := congrArg (fun z : B => (2 ^ i : ℕ) • z) he
    have base : y 0 = y (d + 1) := by
      calc
        y 0 = (2 ^ i : ℕ) • y i := by simpa using (descend i 0).symm
        _ = (2 ^ i : ℕ) • y ((d + 1) + i) := by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using eq
        _ = y (d + 1) := descend i (d + 1)
    calc
      y 0 = (2 ^ (d + 1) : ℕ) • y (d + 1) := by simpa using (descend (d + 1) 0).symm
      _ = 0 := by rw [← base, pow_succ, mul_smul, bot, smul_zero]
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite y
  exact hne.lt_or_gt.elim (fun h => collision i j h he) (fun h => collision j i h he.symm)

end DyadicDescent
#print axioms DyadicDescent.finite_target_kills_bottom

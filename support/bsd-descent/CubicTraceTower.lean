import TowerSplitting
import Mathlib.Tactic.Abel

/-! Separate invariant towers from trace-zero towers for cyclic cubic descent. -/
namespace DyadicDescent

/-- On a dyadic tower the cubic trace either detects the bottom or its
complement does. Both operations preserve coherent halves. -/
theorem cubic_trace_tower {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (period : ∀ x, σ (σ (σ x)) = x) (S : ℕ → A)
    (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0) (step : ∀ n, 2 • S (n+1) = S n) :
    ∃ T : ℕ → A, T 0 ≠ 0 ∧ 2 • T 0 = 0 ∧ (∀ n, 2 • T (n+1) = T n) ∧
      ((∀ n, σ (T n) = T n) ∨ (∀ n, T n + σ (T n) + σ (σ (T n)) = 0)) := by
  let tr : A →+ A := AddMonoidHom.id A + σ + σ.comp σ
  have inv (x : A) : σ (tr x) = tr x := by
    change σ (x + σ x + σ (σ x)) = x + σ x + σ (σ x)
    rw [map_add, map_add, period]
    abel
  have lift (f : A →+ A) : 2 • f (S 0) = 0 ∧ ∀ n, 2 • f (S (n+1)) = f (S n) := by
    constructor
    · rw [← map_nsmul, bot, map_zero]
    · intro n
      rw [← map_nsmul, step]
  by_cases h : tr (S 0) = 0
  · let f : A →+ A := 3 • AddMonoidHom.id A - tr
    have nonzero : f (S 0) ≠ 0 := by
      change 3 • S 0 - tr (S 0) ≠ 0
      rw [show 3 • S 0 = 2 • S 0 + S 0 from succ_nsmul _ _, bot, zero_add, h, sub_zero]
      exact nz
    refine ⟨fun n => f (S n), nonzero, (lift f).1, (lift f).2, Or.inr fun n => ?_⟩
    change tr (3 • S n - tr (S n)) = 0
    rw [map_sub, map_nsmul]
    change 3 • tr (S n) - (tr (S n) + σ (tr (S n)) + σ (σ (tr (S n)))) = 0
    simp only [inv]
    abel
  · exact ⟨fun n => tr (S n), h, (lift tr).1, (lift tr).2, Or.inl fun n => inv _⟩

/-- A trace-zero bottom forces three distinct nonzero points in the 2-torsion. -/
theorem cubic_trace_zero_bottom {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (period : ∀ x, σ (σ (σ x)) = x) {x : A} (nz : x ≠ 0) (two : 2 • x = 0)
    (tr : x + σ x + σ (σ x) = 0) :
    σ x ≠ 0 ∧ σ (σ x) ≠ 0 ∧ x ≠ σ x ∧ σ x ≠ σ (σ x) ∧ x ≠ σ (σ x) ∧
      2 • σ x = 0 ∧ 2 • σ (σ x) = 0 := by
  have inj : Function.Injective σ := fun a b h => by
    simpa only [period] using congrArg (fun y => σ (σ y)) h
  have move : x ≠ σ x := by
    intro h
    rw [← h, ← h, ← two_nsmul, two, zero_add] at tr
    exact nz tr
  refine ⟨fun h => nz (inj (h.trans σ.map_zero.symm)), ?_, move,
    fun h => move (inj h), ?_, by rw [← map_nsmul, two, map_zero], ?_⟩
  · intro h
    exact nz ((period x).symm.trans (by rw [h, map_zero]))
  · intro h
    exact move ((congrArg σ h).trans (period x)).symm
  · rw [← map_nsmul, ← map_nsmul, two, map_zero, map_zero]

end DyadicDescent
#print axioms DyadicDescent.cubic_trace_tower
#print axioms DyadicDescent.cubic_trace_zero_bottom

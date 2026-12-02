import ExceptionalDualModel

/-! A split model with nonexceptional source can have an arbitrary congruent-number
curve as its two-isogenous target, including curves with nontrivial finite Sha[2]. -/
namespace DyadicDescent
open WeierstrassCurve

theorem congruent_split_model {K : Type*} [Field K] [CharZero K] (n : K) (hn : n ≠ 0) :
    (descentModel (-6*n) (n^2)).c₆ ≠ 0 ∧
    (⟨Units.mk0 (2 : K) (by norm_num),-4*n,0,0⟩ : VariableChange K) • descentModel (-2*(-6*n)) ((-6*n)^2-4*n^2) =
      descentModel 0 (-n^2) := by
  constructor
  · rw [descent_model_c6,show -32*(-6*n)*(2*(-6*n)^2-9*n^2)=12096*n^3 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · rw [variableChange_def]
    ext <;> simp [descentModel, Units.val_inv_eq_inv_val] <;> ring_nf

end DyadicDescent
#print axioms DyadicDescent.congruent_split_model

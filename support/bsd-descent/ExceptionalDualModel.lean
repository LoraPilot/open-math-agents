import DivisionRootVariableChange

/-! The exceptional two-isogenous model with vanishing c₆ is a congruent-number curve. -/
namespace DyadicDescent
open WeierstrassCurve

theorem descent_model_c6 {K : Type*} [Field K] (a b : K) :
    (descentModel a b).c₆ = -32*a*(2*a^2-9*b) := by
  simp [descentModel,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  <;> ring

theorem exceptional_dual_model {K : Type*} [Field K] [CharZero K] (a b : K)
    (source : (descentModel a b).c₆ ≠ 0)
    (dual : (descentModel (-2*a) (a^2-4*b)).c₆ = 0) :
    a^2 = 36*b ∧ (2*a/3 ≠ 0) ∧
      (⟨1,2*a/3,0,0⟩ : VariableChange K) • descentModel (-2*a) (a^2-4*b) =
        descentModel 0 (-(2*a/3)^2) := by
  have ha : a ≠ 0 := by
    intro h
    exact source (by simp [descent_model_c6,h])
  have h : 64*a*(36*b-a^2) = 0 := by
    rw [descent_model_c6] at dual
    linear_combination dual
  have hdiff := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) ha)
  have hab : a^2 = 36*b := by linear_combination -hdiff
  refine ⟨hab,div_ne_zero (mul_ne_zero (by norm_num) ha) (by norm_num),?_⟩
  have hb : b = a^2/36 := by linear_combination -hab/36
  rw [variableChange_def,hb]
  ext <;> simp [descentModel] <;> ring

end DyadicDescent
#print axioms DyadicDescent.exceptional_dual_model

import ExceptionalDualModel

/-! The two-isogeny coefficients and residual source roots in the zero-j case. -/
namespace DyadicDescent
open WeierstrassCurve

theorem zero_j_descent_pair {K : Type*} [Field K] [CharZero K] (a b : K)
    [(descentModel a b).IsElliptic] (hj : (descentModel a b).j = 0) :
    ∃ c : K, a = 3*c ∧ b = 3*c^2 ∧ a^2-4*b = -3*c^2 ∧
      (⟨1,-c,0,0⟩ : VariableChange K) • descentModel a b = (⟨0,0,0,0,-c^3⟩ : Affine K) := by
  let E := descentModel a b
  have hc : E.c₄ = 0 := by
    change (↑(E.Δ'⁻¹) : K) * E.c₄^3 = 0 at hj
    exact (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp ((mul_eq_zero.mp hj).resolve_left (Units.ne_zero _))
  have eqn : a^2 = 3*b := by
    simp [E, descentModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hc
    linear_combination hc/16
  refine ⟨a/3, by ring, by linear_combination -eqn/3, by linear_combination 4*eqn/3, ?_⟩
  rw [show b = a^2/3 by linear_combination -eqn/3, variableChange_def]
  ext <;> simp [descentModel] <;> ring

theorem zero_j_source_only_root (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) {c x : K} (hc : c ≠ 0)
    (hx : x*(x^2+3*c*x+3*c^2) = 0) : x = 0 := by
  apply (mul_eq_zero.mp hx).resolve_right
  intro h
  have hs : ((2*x+3*c)/c)^2 = algebraMap ℚ K (-3) := by
    rw [map_neg, map_ofNat]
    field_simp
    linear_combination 4*h
  have hn := congrArg (Algebra.norm ℚ) hs
  rw [map_pow, Algebra.norm_algebraMap] at hn
  rcases hd with hd | hd <;> rw [hd] at hn <;> nlinarith [sq_nonneg (Algebra.norm ℚ ((2*x+3*c)/c))]

end DyadicDescent
#print axioms DyadicDescent.zero_j_descent_pair
#print axioms DyadicDescent.zero_j_source_only_root

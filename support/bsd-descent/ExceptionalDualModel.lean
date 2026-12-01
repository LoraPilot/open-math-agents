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

theorem j_eq_1728_iff_c6_zero {K : Type*} [Field K] (E : Affine K) [E.IsElliptic] :
    E.j = 1728 ↔ E.c₆ = 0 := by
  have d := E.isUnit_Δ.ne_zero
  have scaled : E.j * E.Δ = E.c₄^3 := by
    change (↑(E.Δ'⁻¹) : K) * E.c₄^3 * E.Δ = _
    rw [Units.val_inv_eq_inv_val,E.coe_Δ']
    field_simp
  constructor
  · intro h
    rw [h] at scaled
    apply (pow_eq_zero_iff two_ne_zero).mp
    linear_combination E.c_relation - scaled
  · intro h
    apply mul_right_cancel₀ d
    rw [scaled]
    have rel := E.c_relation
    simpa [h] using rel.symm

theorem exceptional_dual_of_j {K : Type*} [Field K] [CharZero K] (a b : K)
    [(descentModel a b).IsElliptic] [(descentModel (-2*a) (a^2-4*b)).IsElliptic]
    (hs : (descentModel a b).j ≠ 1728) (hd : (descentModel (-2*a) (a^2-4*b)).j = 1728) :
    a^2 = 36*b ∧ (2*a/3 ≠ 0) ∧
      (⟨1,2*a/3,0,0⟩ : VariableChange K) • descentModel (-2*a) (a^2-4*b) =
        descentModel 0 (-(2*a/3)^2) :=
  exceptional_dual_model a b (fun h => hs ((j_eq_1728_iff_c6_zero _).2 h))
    ((j_eq_1728_iff_c6_zero _).1 hd)

/-- A nonzero root of the remaining source factor would produce a square root of two. -/
theorem exceptional_source_root {K : Type*} [Field K] [CharZero K] {a b x : K}
    (hab : a^2 = 36*b) (ha : a ≠ 0) (hx : x^2 + a*x + b = 0) :
    (3*(2*x+a)/(2*a))^2 = 2 := by
  field_simp
  linear_combination 36*hx + hab

theorem two_nonsquare_small_odd (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) (z : K) : z^2 ≠ 2 := by
  intro hz
  have hn := congrArg (Algebra.norm ℚ) hz
  rw [map_pow, show (2 : K) = algebraMap ℚ K 2 by simp, Algebra.norm_algebraMap] at hn
  have hns : ¬ IsSquare (2 : ℚ) :=
    fun h => (Nat.prime_two.prime.not_isSquare) ((Rat.isSquare_natCast_iff (n := 2)).mp h)
  apply hns
  rcases hd with h | h <;> rw [h] at hn
  · exact ⟨Algebra.norm ℚ z, by linear_combination -hn⟩
  · exact ⟨Algebra.norm ℚ z / 2, by linear_combination -hn/4⟩

/-- In the exceptional case the source cubic has only its marked root over L. -/
theorem exceptional_source_only_root (L : Type*) [Field L] [NumberField L]
    (hd : Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) {a b x : L}
    (hab : a^2 = 36*b) (ha : a ≠ 0) (hx : x*(x^2 + a*x + b) = 0) : x = 0 := by
  exact (mul_eq_zero.mp hx).resolve_right fun h =>
    two_nonsquare_small_odd L hd _ (exceptional_source_root hab ha h)

end DyadicDescent
#print axioms DyadicDescent.exceptional_dual_model
#print axioms DyadicDescent.exceptional_dual_of_j
#print axioms DyadicDescent.exceptional_source_only_root

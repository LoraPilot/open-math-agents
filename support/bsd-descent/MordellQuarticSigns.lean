import MordellTowerQuartics
import RealQuarticTest

/-! Signs of the labels in the two explicit Mordell descent quartics. -/
namespace DyadicDescent

theorem mordell_forward_positive_norm_label (K : Type) [Field K] [NumberField K]
    (degree : Odd (Module.finrank ℚ K)) (b r : K) (nb : b ≠ 0) (nr : r ≠ 0) :
    ∃ s : K, 0 < Algebra.norm ℚ s ∧
      ∀ (V : Type) [Field V] [Algebra K V],
        LocallySolubleQuartic V (-3*b) (3*b^2) r ↔ LocallySolubleQuartic V (-3*b) (3*b^2) s := by
  let D := (-3*b)^2-4*(3*b^2)
  have disc : D = algebraMap ℚ K (-3)*b^2 := by simp [D]; ring
  have negD : Algebra.norm ℚ D < 0 := by
    rw [disc,map_mul,map_pow,Algebra.norm_algebraMap,show (-3:ℚ) = -(3:ℚ) by rfl,degree.neg_pow]
    have n : Algebra.norm ℚ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr nb
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos (by norm_num) _)) (sq_pos_of_ne_zero n)
  by_cases pos : 0 < Algebra.norm ℚ r
  · exact ⟨r,pos,fun _ _ _ => Iff.rfl⟩
  have neg := lt_of_le_of_ne (le_of_not_gt pos) (Algebra.norm_ne_zero_iff.mpr nr)
  refine ⟨D/r,by rw [div_eq_mul_inv,map_mul,Algebra.norm_inv]; rw [←div_eq_mul_inv]; exact div_pos_of_neg_of_neg negD neg,?_⟩
  intro V _ _
  apply locallySolubleQuartic_complement _ _ _ nr
  rw [←show D = (-3*b)^2-4*(3*b^2) from rfl,disc]
  exact mul_ne_zero ((map_ne_zero _).mpr (by norm_num)) (pow_ne_zero _ nb)

theorem mordell_dual_real_sign {K : Type} [Field K] [CharZero K] [Algebra K ℝ] (b r : K)
    (nb : b ≠ 0) (nr : r ≠ 0) :
    LocallySolubleQuartic ℝ (6*b) (-3*b^2) r ↔ 0 < algebraMap K ℝ r := by
  have n : algebraMap K ℝ b ≠ 0 := (map_ne_zero _).mpr nb
  have hb : -3*b^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nb)
  have disc : (6*b)^2-4*(-3*b^2) ≠ 0 := by
    intro h
    have H := congrArg (algebraMap K ℝ) h
    simp only [map_pow,map_sub,map_mul,map_ofNat,map_neg,map_zero] at H
    nlinarith [sq_pos_of_ne_zero n]
  apply (real_quartic_test _ _ _ hb disc nr).trans
  simp only [map_pow,map_neg,map_mul,map_ofNat]
  constructor
  · rintro (h|h|h)
    · exact h
    · nlinarith [sq_pos_of_ne_zero n]
    · nlinarith [sq_pos_of_ne_zero n,h.2]
  · exact Or.inl

end DyadicDescent
#print axioms DyadicDescent.mordell_forward_positive_norm_label
#print axioms DyadicDescent.mordell_dual_real_sign

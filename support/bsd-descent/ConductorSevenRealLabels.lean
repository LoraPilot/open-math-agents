import ConductorSevenQuarticSupport
import RealQuarticTest

/-! The real conditions on the two quartic labels in the conductor-seven cubic. -/
namespace DyadicDescent

theorem seven_real_label_tests (t r : ℝ) (h : t^3+t^2-2*t-1 = 0) (nr : r ≠ 0) :
    let a := 3*t+1
    let b := 3*t^2+2*t-2
    (LocallySolubleQuartic ℝ a b r ↔ 0 < r ∨ t < -1) ∧
    (LocallySolubleQuartic ℝ (-2*a) (a^2-4*b) r ↔ 0 < r ∨ -1 < t) := by
  intro a b
  have hd : 0 < a^2-4*b := by
    have hc : (1+t+t^2)*(a^2-4*b) = 7 := by
      dsimp [a,b]; linear_combination (-3*t-2)*h
    have pos : 0 < 1+t+t^2 := by nlinarith [sq_nonneg (t+1/2)]
    exact pos_of_mul_pos_right (hc ▸ (by norm_num : (0:ℝ) < 7)) pos.le
  have bn : b ≠ 0 := by
    have hc : (-3+t+2*t^2)*b = 7 := by dsimp [b]; linear_combination (6*t+1)*h
    intro z; rw [z,mul_zero] at hc; norm_num at hc
  have dd : (-2*a)^2-4*(a^2-4*b) = 16*b := by ring
  have dn : (-2*a)^2-4*(a^2-4*b) ≠ 0 := dd ▸ mul_ne_zero (by norm_num) bn
  have f := real_quartic_test a b r bn hd.ne' nr
  have g := real_quartic_test (-2*a) (a^2-4*b) r hd.ne' dn nr
  dsimp only at f g
  rw [f,g]
  simp only [Algebra.algebraMap_self_apply,dd]
  have tm : t ≠ -1 := by rintro rfl; norm_num at h
  rcases lt_or_gt_of_ne tm with lo | hi
  · have cut : t < -(3/2 : ℝ) := by
      by_contra! contra
      have prod := mul_nonneg (show 0 ≤ t+3/2 by linarith) (sq_nonneg t)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show t+1 ≤ 0 by linarith)
        (show 0 ≤ t+3/2 by linarith)]
    have bp : 0 < b := by dsimp [b]; nlinarith [sq_nonneg (t+3/2)]
    have an : a < 0 := by dsimp [a]; linarith
    have dualpos : 0 < 16*b := by positivity
    have duala : 0 < -2*a := by linarith
    simp [lo,lo.not_gt,an,bp,hd.not_gt,dualpos.not_gt,an.not_gt]
  · have alt : b < 0 ∨ 0 < a := by
      by_cases neg : t ≤ 0
      · left; dsimp [b]; nlinarith [mul_nonpos_of_nonpos_of_nonneg neg (show 0 ≤ t+1 by linarith)]
      · right; dsimp [a]; linarith
    rcases alt with bn | ap
    · have dneg : 16*b < 0 := by linarith
      simp [hi,hi.not_gt,hd.not_gt,bn.not_gt,dneg]
    · have an : -2*a < 0 := by linarith
      simp [hi,hi.not_gt,ap.not_gt,hd.not_gt,hd,ap]

end DyadicDescent
#print axioms DyadicDescent.seven_real_label_tests

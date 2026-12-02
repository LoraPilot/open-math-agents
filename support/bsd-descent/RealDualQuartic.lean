import MiddleRootQuartic
import Mathlib.Analysis.Real.Sqrt

/-! A real sign test for the dual quartic at the smallest marked root. -/
namespace DyadicDescent
open WeierstrassCurve

theorem real_dual_quartic_sign {K : Type} [Field K] [Algebra K ℝ] (a b r : K)
    (nr : r ≠ 0) (ha : algebraMap K ℝ a ≤ 0) (hb : 0 < algebraMap K ℝ b) :
    LocallySolubleQuartic ℝ (-2*a) (a^2-4*b) r ↔ 0 < algebraMap K ℝ r := by
  let f := algebraMap K ℝ
  change f a ≤ 0 at ha
  change 0 < f b at hb
  have hr : f r ≠ 0 := (map_ne_zero f).mpr nr
  constructor
  · rintro ⟨u,v,w,uv,eq⟩
    change f r*w^2 = (f r)^2*u^4-2*f (-2*a)*f r*u^2*v^2+
      ((f (-2*a))^2-4*f (a^2-4*b))*v^4 at eq
    simp only [map_mul,map_neg,map_ofNat,map_sub,map_pow] at eq
    by_contra! h
    change f r ≤ 0 at h
    have cross := mul_nonneg (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha h)
      (sq_nonneg u)) (sq_nonneg v)
    have lhs := mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg w)
    have first := mul_nonneg (sq_nonneg (f r)) (show 0 ≤ u^4 by positivity)
    rcases uv with hu | hv
    · have hp := mul_pos (sq_pos_of_ne_zero hr) (pow_pos (abs_pos.mpr hu) 4)
      rw [←abs_pow,abs_of_nonneg (show 0 ≤ u^4 by positivity)] at hp
      nlinarith [mul_nonneg hb.le (show 0 ≤ v^4 by positivity)]
    · have hp := mul_pos hb (pow_pos (abs_pos.mpr hv) 4)
      rw [←abs_pow,abs_of_nonneg (show 0 ≤ v^4 by positivity)] at hp
      nlinarith
  · intro h
    refine ⟨1,0,Real.sqrt (f r),Or.inl one_ne_zero,?_⟩
    simp [f,Real.sq_sqrt h.le,pow_two]

end DyadicDescent
#print axioms DyadicDescent.real_dual_quartic_sign

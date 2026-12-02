import RealDualQuartic

/-! Exact real solubility for negative labels in either isogeny direction. -/
namespace DyadicDescent

theorem negative_real_quartic_iff {K : Type} [Field K] [CharZero K] [Algebra K ℝ]
    (a b r : K) (hr : algebraMap K ℝ r < 0) :
    let f := algebraMap K ℝ
    LocallySolubleQuartic ℝ a b r ↔
      0 ≤ f b ∧ (f a ≤ 0 ∨ (f a)^2-4*f b ≤ 0) := by
  intro f
  change f r < 0 at hr
  have nr : r ≠ 0 := fun h => hr.ne (h ▸ map_zero f)
  constructor
  · intro sol
    obtain ⟨x,y,h⟩ := norm_of_soluble_ratio_quartic a b r nr sol
    change x^2-f r*y^2 = f b at h
    refine ⟨by nlinarith [sq_nonneg x,mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg y)],?_⟩
    by_contra! bad
    obtain ⟨u,v,w,uv,eq⟩ := sol
    change f r*w^2=(f r)^2*u^4-2*f a*f r*u^2*v^2+((f a)^2-4*f b)*v^4 at eq
    have lhs := mul_nonpos_of_nonpos_of_nonneg hr.le (sq_nonneg w)
    have cross := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos bad.1.le hr.le)
        (sq_nonneg u)) (sq_nonneg v)
    rcases uv with hu | hv
    · have hp : 0 < (f r)^2*u^4 := mul_pos (sq_pos_of_ne_zero hr.ne) (by positivity)
      nlinarith [mul_nonneg bad.2.le (show 0 ≤ v^4 by positivity)]
    · have hp : 0 < ((f a)^2-4*f b)*v^4 := mul_pos bad.2 (by positivity)
      nlinarith [mul_nonneg (sq_nonneg (f r)) (show 0 ≤ u^4 by positivity)]
  · rintro ⟨hb,ha | hd⟩
    · let u := Real.sqrt (f a/f r)
      let w := Real.sqrt (-(4*f b)/f r)
      have hu : u^2=f a/f r := Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨ha,hr.le⟩))
      have hw : w^2= -(4*f b)/f r := Real.sq_sqrt
        (div_nonneg_iff.mpr (Or.inr ⟨by linarith,hr.le⟩))
      refine ⟨u,1,w,Or.inr one_ne_zero,?_⟩
      change f r*w^2 = _
      rw [hw,show u^4=(u^2)^2 by ring,hu]
      change f r * _ = (f r)^2*_ - 2*f a*f r*_*1^2+((f a)^2-4*f b)*1^4
      field_simp [hr.ne]; ring
    · let d := (f a)^2-4*f b
      have hw := Real.sq_sqrt (div_nonneg_iff.mpr (Or.inr ⟨hd,hr.le⟩))
      refine ⟨0,1,Real.sqrt (d/f r),Or.inr one_ne_zero,?_⟩
      change f r*(Real.sqrt (d/f r))^2 = _
      rw [show (Real.sqrt (d/f r))^2=d/f r from hw]
      simp [d,f,hr.ne, mul_div_cancel₀]

end DyadicDescent
#print axioms DyadicDescent.negative_real_quartic_iff

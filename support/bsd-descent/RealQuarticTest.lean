import QuarticShaMembership
import Mathlib.Analysis.Real.Sqrt

/-! Exact sign test for the ratio quartic at a real embedding. -/

namespace DyadicDescent

theorem real_quartic_test {K : Type} [Field K] [Algebra K ℝ] (a b r : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hr : r ≠ 0) :
    let j := algebraMap K ℝ
    LocallySolubleQuartic ℝ a b r ↔ 0 < j r ∨ (j a)^2-4*j b < 0 ∨ (j a < 0 ∧ 0 < j b) := by
  intro j
  have nr := (map_ne_zero j).mpr hr
  have nb := (map_ne_zero j).mpr hb
  have nd : (j a)^2-4*j b ≠ 0 := by simpa [j,map_ofNat] using (map_ne_zero j).mpr hd
  change (∃ u v w : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ j r*w^2=(j r)^2*u^4-2*j a*j r*u^2*v^2+
    ((j a)^2-4*j b)*v^4) ↔ _
  constructor
  · rintro ⟨u,v,w,n,eq⟩
    by_contra! bad
    have neg : j r < 0 := lt_of_le_of_ne bad.1 nr
    have pos : 0 < (j a)^2-4*j b := lt_of_le_of_ne bad.2.1 nd.symm
    have nv : v ≠ 0 := by
      rintro rfl
      have nu := n.resolve_right (by simp)
      nlinarith [mul_pos (sq_pos_of_ne_zero nr) (pow_pos (sq_pos_of_ne_zero nu) 2),
        mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg w)]
    have nw := mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg w)
    by_cases ha : j a < 0
    · have bn := lt_of_le_of_ne (bad.2.2 ha) nb
      nlinarith [sq_nonneg (j r*u^2-j a*v^2),mul_neg_of_neg_of_pos bn (pow_pos (sq_pos_of_ne_zero nv) 2)]
    · have mixed := mul_nonneg (mul_nonneg (mul_nonneg (le_of_not_gt ha) (neg_nonneg.mpr neg.le)) (sq_nonneg u)) (sq_nonneg v)
      nlinarith [mul_pos pos (pow_pos (sq_pos_of_ne_zero nv) 2),sq_nonneg (j r*u^2)]
  · intro sign
    by_cases rp : 0 < j r
    · refine ⟨1,0,Real.sqrt (j r),Or.inl one_ne_zero,?_⟩
      rw [Real.sq_sqrt rp.le]; ring
    have neg : j r < 0 := lt_of_le_of_ne (le_of_not_gt rp) nr
    rcases sign with h|h|⟨ha,bp⟩
    · exact (rp h).elim
    · refine ⟨0,1,Real.sqrt (((j a)^2-4*j b)/j r),Or.inr one_ne_zero,?_⟩
      rw [Real.sq_sqrt (div_pos_of_neg_of_neg h neg).le]; field_simp; ring
    · let u := Real.sqrt (j a/j r)
      have root : u^2=j a/j r := Real.sq_sqrt (div_pos_of_neg_of_neg ha neg).le
      refine ⟨u,1,Real.sqrt ((-4*j b)/j r),Or.inr one_ne_zero,?_⟩
      rw [Real.sq_sqrt (div_pos_of_neg_of_neg (by linarith) neg).le,show u^4=(u^2)^2 by ring,root]
      field_simp; ring

end DyadicDescent
#print axioms DyadicDescent.real_quartic_test

import LocallySolubleSplitTwist
import Mathlib.Analysis.Real.Sqrt

/-! At a real embedding the two simultaneous quadratic equations reduce to
feasibility of two linear inequalities on a half-line, plus the point at infinity. -/
namespace DyadicDescent

theorem real_split_twist_iff {K : Type} [Field K] [Algebra K ℝ] (a B r d : K)
    (nr : r ≠ 0) (nd : d ≠ 0) :
    let f := algebraMap K ℝ
    SolubleSplitTwist ℝ a B r d ↔
      (0 ≤ f r / f d ∧ 0 ≤ 1 / f d) ∨ ∃ t : ℝ, 0 ≤ t ∧
        0 ≤ (f r*t-(f a+2*f B))/f d ∧ 0 ≤ (f r*t-(f a-2*f B))/(f r*f d) := by
  intro f
  have hr := (map_ne_zero f).mpr nr
  have hd := (map_ne_zero f).mpr nd
  constructor
  · rintro ⟨u,v,x,y,uv,hx,hy⟩
    change f r*u^2-(f a+2*f B)*v^2=f d*x^2 at hx
    change f r*u^2-(f a-2*f B)*v^2=f r*f d*y^2 at hy
    by_cases hv : v = 0
    · subst v
      have hu := uv.resolve_right (by simp)
      left
      have ex : f r / f d = (x/u)^2 := by field_simp [hd,hu]; nlinarith [hx]
      have ey : 1 / f d = (y/u)^2 := by
        have h : f r*(u^2-f d*y^2)=0 := by nlinarith [hy]
        have := (mul_eq_zero.mp h).resolve_left hr
        field_simp [hd,hu]; nlinarith
      rw [ex,ey]; exact ⟨sq_nonneg _,sq_nonneg _⟩
    · right
      refine ⟨(u/v)^2,sq_nonneg _,?_,?_⟩
      · have eq : (f r*(u/v)^2-(f a+2*f B))/f d=(x/v)^2 := by
          field_simp [hv,hd]; nlinarith [hx]
        exact eq.symm ▸ sq_nonneg _
      · have eq : (f r*(u/v)^2-(f a-2*f B))/(f r*f d)=(y/v)^2 := by
          field_simp [hv,hr,hd]; nlinarith [hy]
        exact eq.symm ▸ sq_nonneg _
  · rintro (⟨hx,hy⟩ | ⟨t,ht,hx,hy⟩)
    · refine ⟨1,0,Real.sqrt (f r/f d),Real.sqrt (1/f d),Or.inl one_ne_zero,?_,?_⟩ <;>
        simp only [one_pow,zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero,sub_zero,
          Real.sq_sqrt hx,Real.sq_sqrt hy] <;> field_simp [hd] <;> ring
    · refine ⟨Real.sqrt t,1,Real.sqrt ((f r*t-(f a+2*f B))/f d),
        Real.sqrt ((f r*t-(f a-2*f B))/(f r*f d)),Or.inr one_ne_zero,?_,?_⟩ <;>
        simp only [Real.sq_sqrt ht,Real.sq_sqrt hx,Real.sq_sqrt hy,one_pow,mul_one] <;>
        field_simp [hr,hd] <;> ring


/-- The four sign combinations of the two squareclass labels give a
quantifier-free real-place test. -/
theorem real_split_twist_signs {K : Type} [Field K] [Algebra K ℝ] (a B r d : K)
    (nr : r ≠ 0) (nd : d ≠ 0) :
    let f := algebraMap K ℝ
    SolubleSplitTwist ℝ a B r d ↔
      if 0 < f r then 0 < f d ∨ (0 ≤ f a+2*f B ∧ 0 ≤ f a-2*f B)
      else if 0 < f d then f a+2*f B ≤ 0 ∧ f B ≤ 0
      else f a-2*f B ≤ 0 ∧ 0 ≤ f B := by
  intro f
  refine (real_split_twist_iff a B r d nr nd).trans ?_
  change ((0 ≤ f r / f d ∧ 0 ≤ 1 / f d) ∨ ∃ t : ℝ, 0 ≤ t ∧
    0 ≤ (f r*t-(f a+2*f B))/f d ∧ 0 ≤ (f r*t-(f a-2*f B))/(f r*f d)) ↔ _
  have hr := (map_ne_zero f).mpr nr
  have hd := (map_ne_zero f).mpr nd
  by_cases rp : 0 < f r
  · rw [if_pos rp]
    by_cases dp : 0 < f d
    · exact ⟨fun _ => Or.inl dp,fun _ => Or.inl ⟨div_nonneg rp.le dp.le,by positivity⟩⟩
    · have dn : f d < 0 := lt_of_le_of_ne (le_of_not_gt dp) hd
      have prod := mul_neg_of_pos_of_neg rp dn
      simp only [dp,false_or, le_div_iff_of_neg dn,le_div_iff_of_neg prod,zero_mul]
      constructor
      · rintro (h | ⟨t,ht,hx,hy⟩)
        · linarith
        · have := mul_nonneg rp.le ht
          exact ⟨by linarith,by linarith⟩
      · rintro ⟨hx,hy⟩
        exact Or.inr ⟨0,le_rfl,by linarith,by linarith⟩
  · rw [if_neg rp]
    have rn : f r < 0 := lt_of_le_of_ne (le_of_not_gt rp) hr
    by_cases dp : 0 < f d
    · rw [if_pos dp]
      have prod := mul_neg_of_neg_of_pos rn dp
      simp only [le_div_iff₀ dp,le_div_iff_of_neg prod,zero_mul]
      constructor
      · rintro (h | ⟨t,ht,hx,hy⟩)
        · linarith
        · have := mul_nonpos_of_nonpos_of_nonneg rn.le ht
          exact ⟨by linarith,by linarith⟩
      · rintro ⟨ha,hB⟩
        refine Or.inr ⟨(f a+2*f B)/f r,(le_div_iff_of_neg rn).mpr (by simpa using ha),?_,?_⟩ <;>
          rw [mul_div_cancel₀ _ hr] <;> linarith
    · rw [if_neg dp]
      have dn : f d < 0 := lt_of_le_of_ne (le_of_not_gt dp) hd
      have prod := mul_pos_of_neg_of_neg rn dn
      simp only [le_div_iff_of_neg dn,le_div_iff₀ prod,zero_mul]
      constructor
      · rintro (h | ⟨t,ht,hx,hy⟩)
        · linarith
        · have := mul_nonpos_of_nonpos_of_nonneg rn.le ht
          exact ⟨by linarith,by linarith⟩
      · rintro ⟨ha,hB⟩
        refine Or.inr ⟨(f a-2*f B)/f r,(le_div_iff_of_neg rn).mpr (by simpa using ha),?_,?_⟩ <;>
          rw [mul_div_cancel₀ _ hr] <;> linarith

end DyadicDescent
#print axioms DyadicDescent.real_split_twist_iff
#print axioms DyadicDescent.real_split_twist_signs

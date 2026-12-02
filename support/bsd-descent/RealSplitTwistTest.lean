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

end DyadicDescent
#print axioms DyadicDescent.real_split_twist_iff

import SplitCoverFiber

/-! Derivative labels at a vanishing factor give the same two squareclass
coordinates on ordinary and ramified fibers of the split covering. -/
namespace DyadicDescent

private theorem complementary_label {K : Type*} [Field K] (p q s t : K)
    (np : p ≠ 0) (ns : s ≠ 0) (nt : t ≠ 0) (sq : IsSquare (p/s)) :
    IsSquare (p*q/t) ↔ IsSquare (q/(s*t)) := by
  obtain ⟨v,hv⟩ := sq
  have hp : p=s*v^2 := by rw [div_eq_iff ns] at hv; linear_combination hv
  have nv : v ≠ 0 := by intro z; exact np (by simp [hp,z])
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w/(s*v),?_⟩
    rw [div_eq_iff nt,hp] at hw
    field_simp [ns,nt,nv]; linear_combination hw
  · rintro ⟨w,hw⟩
    refine ⟨s*v*w,?_⟩
    rw [div_eq_iff (mul_ne_zero ns nt)] at hw
    rw [hp]; field_simp [nt]; linear_combination hw

theorem uniform_split_fiber_iff {K : Type*} [Field K] [DecidableEq K] (a B r d X Y : K)
    (nr : r ≠ 0) (nd : d ≠ 0) (ne : a+2*B ≠ 0)
    (curve : Y^2=X*(X-(a+2*B))*(X-(a-2*B))) :
    let e := a+2*B
    let f := a-2*B
    let L := if X=0 then (X-e)*(X-f) else X
    let M := if X=e then X*(X-f) else X-e
    (∃ u v w : K, X=r*u^2 ∧ X-e=d*v^2 ∧ X-f=r*d*w^2 ∧ Y=r*d*u*v*w) ↔
      IsSquare (L/r) ∧ IsSquare (M/d) := by
  intro e f L M
  by_cases z : X=0
  · have other : X ≠ e := z ▸ Ne.symm ne
    have np := sub_ne_zero.mpr other
    rw [split_cover_branch_fiber_iff a B r d X Y nr nd (.inl z) curve]
    change ((if X=0 then IsSquare ((X-e)/d) else IsSquare (X/r)) ∧ _) ↔ _
    simp only [L,M,if_pos z,if_neg other]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(complementary_label _ _ d r np nd nr h).mpr (by simpa [mul_comm d r] using k),h⟩
    · rintro ⟨h,k⟩
      exact ⟨k,by simpa [mul_comm d r] using (complementary_label _ _ d r np nd nr k).mp h⟩
  · by_cases root : X=e
    · rw [split_cover_branch_fiber_iff a B r d X Y nr nd (.inr root) curve]
      simp only [L,M,if_neg z,if_pos root]
      exact and_congr_right (fun h => (complementary_label _ _ r d z nr nd h).symm)
    · exact (split_cover_fiber_iff a B r d X Y nr nd z (sub_ne_zero.mpr root) curve).trans
        (by simp only [L,M,if_neg z,if_neg root]; rfl)

end DyadicDescent
#print axioms DyadicDescent.uniform_split_fiber_iff

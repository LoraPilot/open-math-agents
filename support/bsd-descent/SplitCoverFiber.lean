import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Away from the first two branch points, only two squareclass tests are
needed to lift a prescribed affine point, with its given ordinate. -/
namespace DyadicDescent

theorem split_cover_fiber_iff {K : Type*} [Field K] (a B r d X Y : K)
    (nr : r ≠ 0) (nd : d ≠ 0) (nx : X ≠ 0) (ne : X-(a+2*B) ≠ 0)
    (curve : Y^2=X*(X-(a+2*B))*(X-(a-2*B))) :
    (∃ u v w : K, X=r*u^2 ∧ X-(a+2*B)=d*v^2 ∧ X-(a-2*B)=r*d*w^2 ∧
      Y=r*d*u*v*w) ↔ IsSquare (X/r) ∧ IsSquare ((X-(a+2*B))/d) := by
  constructor
  · rintro ⟨u,v,w,hu,hv,_,_⟩
    exact ⟨⟨u,by rw [hu]; field_simp [nr]⟩,
      ⟨v,by rw [hv]; field_simp [nd]⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have xu : X=r*u^2 := by rw [div_eq_iff nr] at hu; linear_combination hu
    have xv : X-(a+2*B)=d*v^2 := by rw [div_eq_iff nd] at hv; linear_combination hv
    have nu : u ≠ 0 := by intro z; exact nx (by simp [xu,z])
    have nv : v ≠ 0 := by intro z; exact ne (by simpa [z] using xv)
    let c := r*d*u*v
    have nc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero nr nd) nu) nv
    refine ⟨u,v,Y/c,xu,xv,?_,(mul_div_cancel₀ _ nc).symm⟩
    have h : Y^2=(r*u^2)*(d*v^2)*(X-(a-2*B)) :=
      curve.trans (congrArg₂ (fun i j => i*j*(X-(a-2*B))) xu xv)
    field_simp [nc]
    dsimp [c]; linear_combination -r*d*h

/-- At either excluded branch point the ordinate is zero. Test the two
remaining factors, which avoids division by a vanishing coordinate. -/
theorem split_cover_branch_fiber_iff {K : Type*} [Field K] (a B r d X Y : K)
    [DecidableEq K] (nr : r ≠ 0) (nd : d ≠ 0) (branch : X=0 ∨ X=a+2*B)
    (curve : Y^2=X*(X-(a+2*B))*(X-(a-2*B))) :
    (∃ u v w : K, X=r*u^2 ∧ X-(a+2*B)=d*v^2 ∧ X-(a-2*B)=r*d*w^2 ∧
      Y=r*d*u*v*w) ↔
      (if X=0 then IsSquare ((X-(a+2*B))/d) else IsSquare (X/r)) ∧
      IsSquare ((X-(a-2*B))/(r*d)) := by
  classical
  have nrd := mul_ne_zero nr nd
  have yz : Y=0 := by
    rcases branch with h|h <;> simpa [h] using curve
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,_⟩
    constructor
    · split
      · exact ⟨v,by rw [hv]; field_simp [nd]⟩
      · exact ⟨u,by rw [hu]; field_simp [nr]⟩
    · exact ⟨w,by rw [hw]; field_simp [nrd]⟩
  · rintro ⟨h,⟨w,hw⟩⟩
    have eqw : X-(a-2*B)=r*d*w^2 := by rw [div_eq_iff nrd] at hw; linear_combination hw
    split at h
    · rename_i hx
      obtain ⟨v,hv⟩ := h
      refine ⟨0,v,w,by simp [hx],?_,eqw,by simp [yz]⟩
      rw [div_eq_iff nd] at hv; linear_combination hv
    · rename_i hx
      obtain ⟨u,hu⟩ := h
      refine ⟨u,0,w,?_,by simp [branch.resolve_left hx],eqw,by simp [yz]⟩
      rw [div_eq_iff nr] at hu; linear_combination hu

end DyadicDescent
#print axioms DyadicDescent.split_cover_fiber_iff
#print axioms DyadicDescent.split_cover_branch_fiber_iff

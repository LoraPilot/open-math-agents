import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Given an affine point on the first conic, a secant parametrizes the
remaining global compatibility test by a single quartic square condition. -/
namespace DyadicDescent

theorem split_fiber_quartic_iff {K : Type} [Field K] [CharZero K] (a B r d u x : K)
    (base : r*u^2-(a+2*B)=d*x^2) (smooth : a+2*B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0) :
    (∃ U X Y : K, r*U^2-(a+2*B)=d*X^2 ∧ r*U^2-(a-2*B)=r*d*Y^2) ↔
      (∃ Y : K, r*u^2-(a-2*B)=r*d*Y^2) ∨
      ∃ q W : K, let D := r-d*q^2
                 let N := u*D-2*(r*u-d*x*q)
                 D ≠ 0 ∧ r*N^2-(a-2*B)*D^2=r*d*W^2 := by
  constructor
  · rintro ⟨U,X,Y,h₁,h₂⟩
    by_cases same : U=u
    · exact Or.inl ⟨Y,same ▸ h₂⟩
    let q := (X-x)/(U-u)
    let D := r-d*q^2
    have du : U-u ≠ 0 := sub_ne_zero.mpr same
    have line : q*(U-u)=X-x := div_mul_cancel₀ _ du
    have root : D*(U-u) = -2*(r*u-d*x*q) := by
      apply mul_right_cancel₀ du
      dsimp [D]
      linear_combination h₁-base-d*(q*(U-u)+X-x+2*x)*line
    have nD : D ≠ 0 := by
      intro z
      have lin : r*u=d*x*q := by rw [z,zero_mul] at root; linear_combination root / 2
      have rd : r=d*q^2 := sub_eq_zero.mp z
      have qn : q ≠ 0 := by intro zq; apply nr; rw [rd,zq]; ring
      have xu : q*u=x := by
        apply mul_left_cancel₀ (mul_ne_zero nd qn)
        linear_combination (norm := ring) lin-u*(sub_eq_zero.mpr rd)
      apply smooth
      rw [rd,←xu] at base
      linear_combination -base
    refine Or.inr ⟨q,Y*D,nD,?_⟩
    change r*(u*D-2*(r*u-d*x*q))^2-(a-2*B)*D^2=r*d*(Y*D)^2
    have num : u*D-2*(r*u-d*x*q)=U*D := by linear_combination -root
    rw [num]; linear_combination D^2*h₂
  · rintro (⟨Y,hY⟩ | ⟨q,W,nD,eq⟩)
    · exact ⟨u,x,Y,base,hY⟩
    let D := r-d*q^2
    let h := -2*(r*u-d*x*q)/D
    have dh : h*D = -2*(r*u-d*x*q) := div_mul_cancel₀ _ nD
    refine ⟨u+h,x+q*h,W/D,?_,?_⟩
    · dsimp [D] at dh
      linear_combination base+h*dh
    · have num : (u+h)*D=u*D-2*(r*u-d*x*q) := by linear_combination dh
      apply mul_right_cancel₀ (pow_ne_zero 2 nD)
      change (r*(u+h)^2-(a-2*B))*D^2=(r*d*(W/D)^2)*D^2
      rw [show (r*d*(W/D)^2)*D^2=r*d*W^2 by field_simp [D, nD]]
      linear_combination eq+r*((u+h)*D+(u*D-2*(r*u-d*x*q)))*num

end DyadicDescent
#print axioms DyadicDescent.split_fiber_quartic_iff

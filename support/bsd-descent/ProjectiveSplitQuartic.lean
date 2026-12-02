import SplitFiberQuartic
import LocallySolubleSplitTwist

/-! Complete the secant test for a split twist, including the projective fiber at infinity. -/
namespace DyadicDescent

theorem projective_split_quartic_iff {K : Type} [Field K] [CharZero K] (a B r d u x : K)
    (base : r*u^2-(a+2*B)=d*x^2) (smooth : a+2*B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0) :
    SolubleSplitTwist K a B r d ↔
      (IsSquare r ∧ IsSquare d) ∨ (∃ Y : K, r*u^2-(a-2*B)=r*d*Y^2) ∨
      ∃ q W : K, let D := r-d*q^2
                 let N := u*D-2*(r*u-d*x*q)
                 D ≠ 0 ∧ r*N^2-(a-2*B)*D^2=r*d*W^2 := by
  rw [←split_fiber_quartic_iff a B r d u x base smooth nr nd]
  constructor
  · rintro ⟨U,V,X,Y,n,h₁,h₂⟩
    change r*U^2-(a+2*B)*V^2=d*X^2 at h₁
    change r*U^2-(a-2*B)*V^2=r*d*Y^2 at h₂
    by_cases v : V = 0
    · subst V
      have nu := n.resolve_right (by simp)
      have eq : U^2=d*Y^2 := by
        apply mul_left_cancel₀ nr
        simpa [mul_assoc] using h₂
      have ny : Y ≠ 0 := by
        intro z
        exact nu (by simpa [z] using eq)
      refine Or.inl ⟨⟨X/Y,?_⟩,⟨U/Y,?_⟩⟩
      · have rel : d*(r*Y^2-X^2)=0 := by linear_combination h₁-r*eq
        have h := (mul_eq_zero.mp rel).resolve_left nd
        field_simp [ny]; linear_combination h
      · field_simp [ny]; linear_combination -eq
    · refine Or.inr ⟨U/V,X/V,Y/V,?_,?_⟩ <;> field_simp [v]
      · linear_combination h₁
      · linear_combination h₂
  · rintro (⟨⟨R,hR⟩,⟨D,hD⟩⟩ | ⟨U,X,Y,h₁,h₂⟩)
    · have nD : D ≠ 0 := by intro z; exact nd (by simp [hD,z])
      refine ⟨D,0,R,1,Or.inl nD,?_,?_⟩
      · change r*D^2-(a+2*B)*0^2=d*R^2
        rw [hR,hD]; ring
      · change r*D^2-(a-2*B)*0^2=r*d*1^2
        rw [hD]; ring
    · exact ⟨U,1,X,Y,Or.inr one_ne_zero,by simpa using h₁,by simpa using h₂⟩

end DyadicDescent
#print axioms DyadicDescent.projective_split_quartic_iff

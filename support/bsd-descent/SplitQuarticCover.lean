import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ByContra

/-! Projective coordinates for the map from the binary quartic to the isogenous
Weierstrass model. The same formula sends a zero secant denominator to infinity. -/
namespace DyadicDescent

theorem split_quartic_cover {K : Type*} [Field K] [CharZero K] (a B r d u x s t W : K)
    (base : r*u^2-(a+2*B)=d*x^2) (smooth : a+2*B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0)
    (direction : s ≠ 0 ∨ t ≠ 0) :
    let D := r*t^2-d*s^2
    let h := -2*(r*u*t-d*x*s)
    let N := u*D+t*h
    let M := x*D+s*h
    let X := r*N^2*D
    let Y := r*d*N*M*W
    let Z := D^3
    r*N^2-(a-2*B)*D^2=r*d*W^2 →
      Y^2*Z=X^3-2*a*X^2*Z+(a^2-4*B^2)*X*Z^2 ∧
      (Z ≠ 0 ∨ (X=0 ∧ Y ≠ 0 ∧ Z=0)) := by
  intro D h N M X Y Z second
  have first : r*N^2-(a+2*B)*D^2=d*M^2 := by
    dsimp [N,M,D,h]; linear_combination (r*t^2-d*s^2)^2*base
  constructor
  · have prod := congrArg₂ (· * ·) first second
    dsimp [X,Y,Z]; linear_combination -r*N^2*D^3*prod
  · by_cases z : D=0
    · have nt : t ≠ 0 := by
        intro ht
        have hs := direction.resolve_right (fun nt => nt ht)
        exact (mul_ne_zero nd (pow_ne_zero 2 hs)) (by simpa [D,ht] using z)
      have nn : N ≠ 0 := by
        intro n
        have hh : h=0 := (mul_eq_zero.mp (by simpa [N,z] using n : t*h=0)).resolve_left nt
        have rel : r*u*t=d*x*s := by dsimp [h] at hh; linear_combination -hh/2
        apply (mul_ne_zero (mul_ne_zero nr (pow_ne_zero 2 nt)) smooth)
        dsimp [D] at z
        linear_combination -r*t^2*base+(r*u*t+d*x*s)*rel-d*x^2*z
      have nm : M ≠ 0 := by intro m; simp [z,m,nr,nn] at first
      have nw : W ≠ 0 := by intro w; simp [z,w,nr,nn] at second
      exact Or.inr ⟨by simp [X,z],mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero nr nd) nn) nm) nw,by simp [Z,z]⟩
    · exact Or.inl (pow_ne_zero 3 z)

end DyadicDescent
#print axioms DyadicDescent.split_quartic_cover

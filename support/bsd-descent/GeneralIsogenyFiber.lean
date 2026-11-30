import Mathlib.Tactic

namespace DyadicDescent

variable {K : Type*} [Field K] [CharZero K]

/-- Affine formula away from the kernel on y² = x³ + a x² + b x. -/
theorem general_two_isogeny_image (a b x y : K) (hx : x ≠ 0)
    (h : y^2 = x^3 + a*x^2 + b*x) :
    let X := (y/x)^2
    let Y := y*(1-b/x^2)
    Y^2 = X^3 - 2*a*X^2 + (a^2-4*b)*X := by
  dsimp
  have abscissa : (y/x)^2 = (x^2+a*x+b)/x := by
    rw [div_pow,h]
    field_simp
  rw [abscissa,mul_pow,h]
  field_simp
  ring

/-- On the dual curve, a point with nonzero abscissa lifts to the affine
source formula exactly when its abscissa is a square in the ground field. -/
theorem general_two_isogeny_fiber (a b X Y : K) (hb : b ≠ 0) (hX : X ≠ 0)
    (h : Y^2 = X^3 - 2*a*X^2 + (a^2-4*b)*X) :
    (∃ x y : K, x ≠ 0 ∧ y^2 = x^3+a*x^2+b*x ∧ (y/x)^2=X ∧
      y*(1-b/x^2)=Y) ↔ ∃ t : K, t^2=X := by
  constructor
  · rintro ⟨x,y,_,_,eq,_⟩
    exact ⟨y/x,eq⟩
  · rintro ⟨t,rfl⟩
    have ht : t ≠ 0 := fun z => hX (by simp [z])
    let x := (t^2-a+Y/t)/2
    have quad : x^2-(t^2-a)*x+b=0 := by
      dsimp [x]
      field_simp [ht]
      linear_combination h
    have hx : x ≠ 0 := fun z => hb (by simpa [z] using quad)
    refine ⟨x,t*x,hx,?_,by field_simp,?_⟩
    · linear_combination -x*quad
    · field_simp [hx]
      have eq : 2*t*x=t*(t^2-a)+Y := by dsimp [x]; field_simp
      linear_combination x*eq - t*quad

/-- The exceptional target (0,0) has a nonkernel affine preimage exactly
when the other two source two-torsion points split over the ground field. -/
theorem general_two_isogeny_zero_fiber (a b : K) (hb : b ≠ 0) :
    (∃ x : K, x ≠ 0 ∧ x^3+a*x^2+b*x=0) ↔ ∃ t : K, t^2=a^2-4*b := by
  constructor
  · rintro ⟨x,hx,h⟩
    have q : x^2+a*x+b=0 := by
      apply (mul_eq_zero.mp (show x*(x^2+a*x+b)=0 by linear_combination h)).resolve_left hx
    exact ⟨2*x+a,by linear_combination 4*q⟩
  · rintro ⟨t,ht⟩
    let x := (t-a)/2
    have q : x^2+a*x+b=0 := by dsimp [x]; linear_combination ht/4
    exact ⟨x,fun z => hb (by simpa [z] using q),by linear_combination x*q⟩

end DyadicDescent
#print axioms DyadicDescent.general_two_isogeny_image
#print axioms DyadicDescent.general_two_isogeny_fiber
#print axioms DyadicDescent.general_two_isogeny_zero_fiber

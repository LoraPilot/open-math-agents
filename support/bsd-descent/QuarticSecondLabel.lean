import LocallySolubleSplitTwist

/-! A soluble first quartic admits a second label over the same field,
including at the vanishing of the first factor. -/
namespace DyadicDescent

theorem quartic_iff_exists_second_label {K : Type} [Field K] [CharZero K]
    (a B r : K) (nr : r ≠ 0) (nb : B ≠ 0) :
    LocallySolubleQuartic K a (B^2) r ↔ ∃ d : K, d ≠ 0 ∧ SolubleSplitTwist K a B r d := by
  constructor
  · rintro ⟨u,v,w,uv,eq⟩
    change r*w^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*B^2)*v^4 at eq
    let A := r*u^2-(a+2*B)*v^2
    let C := r*u^2-(a-2*B)*v^2
    have prod : A*C=r*w^2 := by dsimp [A,C]; linear_combination -eq
    by_cases h : A=0
    · have nc : C ≠ 0 := by
        intro z
        have hv : B*v^2=0 := by dsimp [A] at h; dsimp [C] at z; linear_combination (z-h)/4
        have zero : v=0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp hv).resolve_left nb)
        have hu := uv.resolve_right (not_not_intro zero)
        exact (mul_ne_zero nr (pow_ne_zero 2 hu)) (by simpa [A,zero] using h)
      refine ⟨C/r,div_ne_zero nc nr,u,v,0,1,uv,?_,?_⟩
      · change A=C/r*0^2; simp [h]
      · change C=r*(C/r)*1^2; field_simp
    · refine ⟨A,h,u,v,1,w/A,uv,?_,?_⟩
      · change A=A*1^2; ring
      · change C=r*A*(w/A)^2
        field_simp [h]
        linear_combination prod
  · rintro ⟨d,nd,u,v,x,y,uv,hx,hy⟩
    refine ⟨u,v,d*x*y,uv,?_⟩
    change r*u^2-(a+2*B)*v^2=d*x^2 at hx
    change r*u^2-(a-2*B)*v^2=r*d*y^2 at hy
    change r*(d*x*y)^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*B^2)*v^4
    convert (congrArg₂ (· * ·) hx hy).symm using 1 <;> ring

theorem four_one_three_global_second_label :
    SolubleSplitTwist ℚ 4 1 3 (-6 : ℚ) := by
  refine ⟨0,1,1,1/3,Or.inr one_ne_zero,?_,?_⟩ <;> norm_num

end DyadicDescent
#print axioms DyadicDescent.quartic_iff_exists_second_label
#print axioms DyadicDescent.four_one_three_global_second_label

import QuarticShaMembership

/-! Global points on the dual quartics for the four unit labels positive at the lowest real root. -/
namespace DyadicDescent

theorem seven_dual_unit_points {K : Type} [Field K] [CharZero K] (t r : K)
    (root : t^3+t^2-2*t-1 = 0)
    (label : r = 1 ∨ r = -(t+1) ∨ r = t*(t+1) ∨ r = -t) :
    LocallySolubleQuartic K (-2*(3*t+1)) ((3*t+1)^2-4*(3*t^2+2*t-2)) r := by
  let a := 3*t+1
  let b := 3*t^2+2*t-2
  suffices ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ r*w^2 =
      r^2*u^4+4*a*r*u^2*v^2+16*b*v^4 by
    obtain ⟨u,v,w,n,h⟩ := this
    refine ⟨u,v,w,n,?_⟩
    change r*w^2 = r^2*u^4-2*(-2*a)*r*u^2*v^2+((-2*a)^2-4*(a^2-4*b))*v^4
    linear_combination h
  rcases label with rfl | rfl | rfl | rfl
  · exact ⟨1,0,1,Or.inl one_ne_zero,by ring⟩
  · refine ⟨2,1,4*t^2-8,Or.inr one_ne_zero,?_⟩
    dsimp [a,b]
    linear_combination (32-16*t^2)*root
  · refine ⟨0,1,12-4*t-8*t^2,Or.inr one_ne_zero,?_⟩
    dsimp [a,b]
    linear_combination (-32-48*t+64*t^2+64*t^3)*root
  · refine ⟨12-4*t-8*t^2,2,-80+32*t+32*t^2,Or.inr (by norm_num),?_⟩
    dsimp [a,b]
    linear_combination (-512+5632*t-768*t^2-17664*t^3+8192*t^4+14336*t^5-4096*t^6-4096*t^7)*root

end DyadicDescent
#print axioms DyadicDescent.seven_dual_unit_points

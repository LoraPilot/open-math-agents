import GeneralIsogenyPoint

namespace DyadicDescent
variable {K : Type*} [Field K] [CharZero K]

/-- The squareclass d is represented on the normalized model precisely when
its homogeneous quartic has a point. The first two alternatives are the
values of descent at infinity and at (0,0), respectively. -/
theorem descent_quartic_iff (a b d : K) (hd : d ≠ 0) :
    (∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧
      d*w^2=d^2*u^4+a*d*u^2*v^2+b*v^4) ↔
    (∃ t : K, t^2=d) ∨ (∃ t : K, b=d*t^2) ∨
      ∃ x y t : K, x ≠ 0 ∧ (descentModel a b).Equation x y ∧ x=d*t^2 := by
  constructor
  · rintro ⟨u,v,w,nonzero,h⟩
    by_cases hv : v=0
    · subst v
      have hu := nonzero.resolve_right (by simp)
      left
      refine ⟨w/u^2,?_⟩
      field_simp [hu]
      grind
    by_cases hu : u=0
    · subst u
      right; left
      refine ⟨w/v^2,?_⟩
      field_simp [hv]
      grind
    right; right
    refine ⟨d*(u/v)^2,d*u*w/v^3,u/v,mul_ne_zero hd (pow_ne_zero _ (div_ne_zero hu hv)),?_,rfl⟩
    rw [model_eq]
    field_simp [hv]
    grind
  · rintro (⟨t,ht⟩|⟨t,ht⟩|⟨x,y,t,hx,e,xt⟩)
    · exact ⟨1,0,t,Or.inl one_ne_zero,by simp [ht,pow_two]⟩
    · exact ⟨0,1,t,Or.inr one_ne_zero,by simp [ht]⟩
    · have hn : t ≠ 0 := fun z => hx (by simp [xt,z])
      refine ⟨t,1,y/(d*t),Or.inr one_ne_zero,?_⟩
      rw [model_eq,xt] at e
      field_simp [hd,hn]
      grind

end DyadicDescent
#print axioms DyadicDescent.descent_quartic_iff

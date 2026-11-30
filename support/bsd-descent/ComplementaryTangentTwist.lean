import QuarticTangents

namespace DyadicDescent

/-- The two tangent quadrics identify twists c and b/c, including when either
lift coordinate vanishes. The coordinate swap is its own inverse. -/
theorem complementary_tangent_twist {F : Type*} [Field F] [CharZero F]
    (b D L c : F) (nb : b ≠ 0) (nc : c ≠ 0) :
    (∃ s h : F, s*h=D ∧ 4*b*h^2=2*c*L-c^2*s^2) ↔
    ∃ s h : F, s*h=D ∧ 4*b*h^2=2*(b/c)*L-(b/c)^2*s^2 := by
  have swap (d : F) (nd : d ≠ 0) (s h : F) (cross : s*h=D)
      (quad : 4*b*h^2=2*d*L-d^2*s^2) :
      ∃ S H : F, S*H=D ∧ 4*b*H^2=2*(b/d)*L-(b/d)^2*S^2 := by
    refine ⟨2*h,s/2,?_,?_⟩
    · rw [←cross]; ring
    · linear_combination (norm := field_simp [nd] <;> ring) (b/d^2)*quad
  constructor
  · rintro ⟨s,h,hs,hq⟩
    exact swap c nc s h hs hq
  · rintro ⟨s,h,hs,hq⟩
    have eq : b/(b/c)=c := by field_simp
    simpa only [eq] using swap (b/c) (div_ne_zero nb nc) s h hs hq

end DyadicDescent
#print axioms DyadicDescent.complementary_tangent_twist

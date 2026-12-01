import FixedTangentChart
import ComplementaryTangentTwist

/-! A vanishing tangent coordinate can be removed by passing to the complementary twist. -/

namespace DyadicDescent

theorem complementary_affine_chart {F : Type*} [Field F] [CharZero F]
    (a b r X Y Z c u w s h : F) (nc : c ≠ 0)
    (pt : AffineTangentChart a b r X Y Z c u w s h) :
    AffineTangentChart a b r X Y Z (b/c) u (-w) (2*h) (s/2) := by
  obtain ⟨curve,ev,cross,quad⟩ := pt
  unfold conicPolar at ev
  refine ⟨by simpa using curve,?_,?_,?_⟩
  · unfold conicPolar
    field_simp [nc]
    linear_combination -c*ev - quad
  · linear_combination cross
  · linear_combination (norm := field_simp [nc] <;> ring) (b/c^2)*quad

theorem regular_affine_chart_or_complement {F : Type*} [Field F] [CharZero F]
    (a b r X Y Z c u w s h : F) (nr : r ≠ 0) (nc : c ≠ 0) (nZ : Z ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (pt : AffineTangentChart a b r X Y Z c u w s h) :
    (s ≠ 0 ∧ AffineTangentChart a b r X Y Z c u w s h) ∨
    (2*h ≠ 0 ∧ AffineTangentChart a b r X Y Z (b/c) u (-w) (2*h) (s/2)) := by
  by_cases ns : s = 0
  · refine Or.inr ⟨mul_ne_zero (by norm_num) ?_,complementary_affine_chart _ _ _ _ _ _ _ _ _ _ _ nc pt⟩
    intro nh
    obtain ⟨_,_,cross,quad⟩ := pt
    have eq : Y*(r*u^2-a)=X := sub_eq_zero.mp (by simpa [ns] using cross.symm)
    have eq' : X*(r*u^2-a)-4*b*Y=0 := by
      simpa [ns,nh,nc] using quad.symm
    apply (mul_ne_zero nr (pow_ne_zero 2 nZ))
    linear_combination -base - X*eq + Y*eq'
  · exact Or.inl ⟨ns,pt⟩

end DyadicDescent
#print axioms DyadicDescent.regular_affine_chart_or_complement

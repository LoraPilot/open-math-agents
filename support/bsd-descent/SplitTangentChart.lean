import FixedTangentChart
import SplitKernelTower

/-! Relate the two split quadrics to the tangent chart at the rational conic point. -/

namespace DyadicDescent

/-- A point on the split intersection gives the tangent chart of twist 2Bd,
including when the first quadric vanishes. -/
theorem split_quadrics_tangent_chart {F : Type*} [Field F] (a B r d u x y : F)
    (hx : r*u^2-(a+2*B)=d*x^2) (hy : r*u^2-(a-2*B)=r*d*y^2) :
    AffineTangentChart a (B^2) r (2*B) 1 0 (2*B*d) u (d*x*y) x (d*x) := by
  refine ⟨?_,?_,?_,?_⟩
  · have prod := congrArg₂ (· * ·) hx hy
    linear_combination -prod
  · unfold conicPolar
    linear_combination 2*B*hx
  · linear_combination -hx
  · linear_combination -8*B^2*d*hx

/-- On the regular locus the tangent-chart point recovers the second
quadric coordinate over the same field. -/
theorem regular_split_chart_quadrics {F : Type*} [Field F] [CharZero F] (a B r d u w s h : F)
    (nb : B ≠ 0) (nd : d ≠ 0) (ns : s ≠ 0)
    (chart : AffineTangentChart a (B^2) r (2*B) 1 0 (2*B*d) u w s h) :
    r*u^2-(a+2*B)=d*s^2 ∧ r*u^2-(a-2*B)=r*d*(w/(d*s))^2 := by
  obtain ⟨quartic,polar,_,_⟩ := chart
  unfold conicPolar at polar
  have first : r*u^2-(a+2*B)=d*s^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) nb)
    linear_combination polar
  refine ⟨first,?_⟩
  field_simp [nd,ns]
  linear_combination -quartic - (r*u^2-(a-2*B))*first

end DyadicDescent
#print axioms DyadicDescent.split_quadrics_tangent_chart
#print axioms DyadicDescent.regular_split_chart_quadrics

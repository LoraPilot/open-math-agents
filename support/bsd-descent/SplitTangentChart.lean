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

/-- At the contracted point the two quadrics recover the chart precisely when
the residual squareclass is trivial. -/
theorem exceptional_split_chart_lift_iff {F : Type*} [Field F] [CharZero F]
    (a B r d u w h : F) (nb : B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0)
    (chart : AffineTangentChart a (B^2) r (2*B) 1 0 (2*B*d) u w 0 h) :
    (∃ y : F, r*u^2-(a+2*B)=d*0^2 ∧ r*u^2-(a-2*B)=r*d*y^2 ∧
      w=d*0*y ∧ h=d*0) ↔ IsSquare (B/(r*d)) := by
  obtain ⟨quartic,_,cross,last⟩ := chart
  have first : r*u^2=a+2*B := by linear_combination -cross
  have second : r*u^2-(a-2*B)=4*B := by rw [first]; ring
  have wz : w=0 := by
    have eq : r*w^2=0 := by linear_combination quartic + (r*u^2-a+2*B)*first
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp eq).resolve_left nr)
  have hz : h=0 := by
    have eq : 4*B^2*h^2=0 := by linear_combination last + 8*B^2*d*first
    have hh := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ nb))
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hh
  constructor
  · rintro ⟨y,_,hy,_,_⟩
    refine ⟨y/2,?_⟩
    rw [second] at hy
    field_simp [nr,nd]
    linear_combination hy
  · rintro ⟨z,hzsq⟩
    have e := (div_eq_iff (mul_ne_zero nr nd)).mp hzsq
    refine ⟨2*z,by rw [first]; ring,?_,by simp [wz],by simp [hz]⟩
    rw [second]
    linear_combination 4*e

/-- The contracted chart point exists for every twist once its branch coordinate
is rational. Its mere existence therefore imposes no condition on the twist. -/
theorem split_branch_chart {F : Type*} [Field F] (a B r d u : F)
    (branch : r*u^2=a+2*B) :
    AffineTangentChart a (B^2) r (2*B) 1 0 (2*B*d) u 0 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -(r*u^2-a+2*B)*branch
  · unfold conicPolar
    linear_combination 2*B*branch
  · linear_combination -branch
  · linear_combination -8*B^2*d*branch

/-- The two opposite tangent charts cover the affine split intersection by
regular points. Exchanging the factors changes the parameter from d to rd. -/
theorem split_quadrics_iff_regular_charts {F : Type*} [Field F] [CharZero F]
    (a B r d u : F) (nb : B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0) :
    (∃ x y : F, r*u^2-(a+2*B)=d*x^2 ∧ r*u^2-(a-2*B)=r*d*y^2) ↔
      (∃ w s h : F, s ≠ 0 ∧ AffineTangentChart a (B^2) r (2*B) 1 0 (2*B*d) u w s h) ∨
      (∃ w s h : F, s ≠ 0 ∧ AffineTangentChart a ((-B)^2) r (2*(-B)) 1 0
        (2*(-B)*(r*d)) u w s h) := by
  constructor
  · rintro ⟨x,y,hx,hy⟩
    by_cases nx : x ≠ 0
    · exact Or.inl ⟨_,_,_,nx,split_quadrics_tangent_chart a B r d u x y hx hy⟩
    · have xz := Classical.not_not.mp nx
      subst x
      have ny : y ≠ 0 := by
        rintro rfl
        apply nb
        linear_combination (hy-hx)/4
      right
      refine ⟨_,_,_,ny,split_quadrics_tangent_chart a (-B) r (r*d) u y 0 ?_ ?_⟩
      · linear_combination hy
      · linear_combination hx
  · rintro (⟨w,s,h,ns,c⟩|⟨w,s,h,ns,c⟩)
    · obtain ⟨hx,hy⟩ := regular_split_chart_quadrics a B r d u w s h nb nd ns c
      exact ⟨_,_,hx,hy⟩
    · obtain ⟨hy,hx⟩ := regular_split_chart_quadrics a (-B) r (r*d) u w s h
        (neg_ne_zero.mpr nb) (mul_ne_zero nr nd) ns c
      refine ⟨r*(w/(r*d*s)),s,?_,?_⟩
      · linear_combination hx
      · linear_combination hy

/-- For a fixed global twist, a completion can supply a point at infinity
exactly when both squareclasses become trivial there. -/
theorem split_quadrics_infinity_iff {F : Type*} [Field F] (r d : F) (nr : r ≠ 0) (nd : d ≠ 0) :
    (∃ u x y : F, u ≠ 0 ∧ r*u^2=d*x^2 ∧ r*u^2=r*d*y^2) ↔
      IsSquare r ∧ IsSquare d := by
  constructor
  · rintro ⟨u,x,y,nu,hx,hy⟩
    have e : u^2=d*y^2 := by
      apply mul_left_cancel₀ nr
      linear_combination hy
    have ny : y ≠ 0 := by rintro rfl; simp [nu] at e
    constructor
    · refine ⟨x/y,?_⟩
      field_simp [ny]
      apply mul_left_cancel₀ nd
      linear_combination hx - r*e
    · refine ⟨u/y,?_⟩
      field_simp [ny]
      linear_combination -e
  · rintro ⟨⟨R,hR⟩,⟨D,hD⟩⟩
    refine ⟨D,R,1,fun h => nd (by simp [hD,h]),?_,?_⟩ <;> rw [hR,hD] <;> ring

/-- Projective solubility for a fixed twist is the union of the affine
intersection and the squareclass test at infinity. -/
theorem projective_split_quadrics_iff {F : Type*} [Field F] (a B r d : F)
    (nr : r ≠ 0) (nd : d ≠ 0) :
    (∃ u v x y : F, (u ≠ 0 ∨ v ≠ 0) ∧ r*u^2-(a+2*B)*v^2=d*x^2 ∧
      r*u^2-(a-2*B)*v^2=r*d*y^2) ↔ (IsSquare r ∧ IsSquare d) ∨
      ∃ u x y : F, r*u^2-(a+2*B)=d*x^2 ∧ r*u^2-(a-2*B)=r*d*y^2 := by
  constructor
  · rintro ⟨u,v,x,y,uv,hx,hy⟩
    by_cases hv : v=0
    · subst v
      exact Or.inl ((split_quadrics_infinity_iff r d nr nd).mp
        ⟨u,x,y,uv.resolve_right (by simp),by simpa using hx,by simpa using hy⟩)
    · right
      refine ⟨u/v,x/v,y/v,?_,?_⟩ <;> field_simp [hv]
      · linear_combination hx
      · linear_combination hy
  · rintro (sq|⟨u,x,y,hx,hy⟩)
    · obtain ⟨u,x,y,nu,hx,hy⟩ := (split_quadrics_infinity_iff r d nr nd).mpr sq
      exact ⟨u,0,x,y,Or.inl nu,by simpa using hx,by simpa using hy⟩
    · exact ⟨u,1,x,y,Or.inr one_ne_zero,by simpa using hx,by simpa using hy⟩

end DyadicDescent
#print axioms DyadicDescent.split_quadrics_tangent_chart
#print axioms DyadicDescent.regular_split_chart_quadrics
#print axioms DyadicDescent.exceptional_split_chart_lift_iff
#print axioms DyadicDescent.split_branch_chart
#print axioms DyadicDescent.split_quadrics_iff_regular_charts
#print axioms DyadicDescent.projective_split_quadrics_iff

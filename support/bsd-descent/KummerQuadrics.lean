import HalfTranslation

/-! Rational realization of three prescribed descent squareclasses in the
affine chart. The roots and squareclasses may live in an extension field. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch.TwoDescent

/-- Fix a square root k of d₁ d₂ d₃. Three proposed coordinates A,B,C
for the descent quadrics produce a point over the base precisely when their
common x-coordinate and signed product descend. -/
theorem rational_realization_iff {K L : Type*} [Field K] [Field L] [CharZero K]
    [CharZero L] [Algebra K L] (E : Affine K) {u v w d₁ d₂ d₃ k A B C : L}
    (roots : TwoDivRoots (E.baseChange L) u v w) (norm : k^2=d₁*d₂*d₃) :
    (∃ x y : K, E.Equation x y ∧
      algebraMap K L x-u=d₁*A^2 ∧ algebraMap K L x-v=d₂*B^2 ∧
      algebraMap K L x-w=d₃*C^2 ∧
      algebraMap K L (2*y+E.a₁*x+E.a₃)=2*(k*A*B*C)) ↔
    (u+d₁*A^2=v+d₂*B^2 ∧ u+d₁*A^2=w+d₃*C^2 ∧
      u+d₁*A^2 ∈ Set.range (algebraMap K L) ∧
      k*A*B*C ∈ Set.range (algebraMap K L)) := by
  constructor
  · rintro ⟨x,y,_,ha,hb,hc,hy⟩
    refine ⟨by linear_combination hb-ha,by linear_combination hc-ha,
      ⟨x,by linear_combination ha⟩,⟨(2*y+E.a₁*x+E.a₃)/2,?_⟩⟩
    rw [map_div₀,map_ofNat,hy]; ring
  · rintro ⟨eqv,eqw,⟨x,hx⟩,⟨t,ht⟩⟩
    let y := t-(E.a₁*x+E.a₃)/2
    have hy : 2*y+E.a₁*x+E.a₃=2*t := by unfold y; ring
    have ha : algebraMap K L x-u=d₁*A^2 := by linear_combination hx
    have hb : algebraMap K L x-v=d₂*B^2 := by linear_combination hx+eqv
    have hc : algebraMap K L x-w=d₃*C^2 := by linear_combination hx+eqw
    have hy' : algebraMap K L (2*y+E.a₁*x+E.a₃)=2*(k*A*B*C) := by rw [hy,map_mul,map_ofNat,ht]
    refine ⟨x,y,?_,ha,hb,hc,hy'⟩
    apply (E.map_equation (algebraMap K L).injective ..).mp
    apply (roots.equation_iff two_ne_zero ..).mpr
    simp only [map_add,map_mul,map_ofNat] at hy'
    change (2*algebraMap K L y+algebraMap K L E.a₁*algebraMap K L x+algebraMap K L E.a₃)^2=_
    rw [hy',ha,hb,hc]
    linear_combination 4*A^2*B^2*C^2*norm

end DyadicDescent
#print axioms DyadicDescent.rational_realization_iff

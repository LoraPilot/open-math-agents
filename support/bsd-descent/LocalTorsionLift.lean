import TowerKummer

/-! Dyadic torsion in the geometric points after a local base change. -/

namespace DyadicDescent
open BSDResearch BSDResearch.TwoDescent WeierstrassCurve
open scoped Classical

theorem dyadic_torsion_in_range (E : Affine ℚ) [E.IsElliptic] {L : Type*} [Field L]
    [al : Algebra ℚ L] (j : AlgebraicClosure ℚ →ₐ[ℚ] L) (n : ℕ) :
    ∀ T : (E.baseChange L).Point, (2^n : ℕ) • T=0 →
      T ∈ (Affine.Point.map (W' := E) j).range := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  letI : Algebra ℚ L := al
  let f := Affine.Point.map (W' := E) j
  obtain ⟨u,v,w,roots⟩ := exists_twoDivRoots E (A := AlgebraicClosure ℚ) two_ne_zero
  have lifts (T : (E.baseChange L).Point) (hT : (2 : ℕ) • T=0) : T ∈ f.range := by
    obtain z|⟨x,y,ns,rfl,hx,hy⟩ := two_torsion_cases (twoDivRoots_map E j roots) two_ne_zero T hT
    · exact z ▸ f.range.zero_mem
    obtain ⟨t,ht,eq⟩ : ∃ t, (t=u ∨ t=v ∨ t=w) ∧ j t=x := by
      rcases hx with h|h|h
      · exact ⟨u,Or.inl rfl,h.symm⟩
      · exact ⟨v,Or.inr (Or.inl rfl),h.symm⟩
      · exact ⟨w,Or.inr (Or.inr rfl),h.symm⟩
    obtain ⟨s,hs,hys,_⟩ := exists_two_torsion roots two_ne_zero ht
    refine ⟨Affine.Point.some _ _ hs,?_⟩
    change Affine.Point.map j (.some t s hs)=_
    rw [Affine.Point.map_some]
    apply (Affine.Point.some.injEq ..).mpr
    refine ⟨eq,?_⟩
    have mapped := congrArg j hys
    have h₁ : j (E.baseChange (AlgebraicClosure ℚ)).a₁=(E.baseChange L).a₁ := j.commutes _
    have h₃ : j (E.baseChange (AlgebraicClosure ℚ)).a₃=(E.baseChange L).a₃ := j.commutes _
    simp only [map_mul,map_ofNat,map_add,map_zero,eq,h₁,h₃] at mapped
    linear_combination (mapped-hy)/2
  induction n with
  | zero => intro T h; exact (show T=0 by simpa using h) ▸ f.range.zero_mem
  | succ n ih =>
    intro T hT
    obtain ⟨P,hP⟩ := ih (2 • T) (by rwa [← mul_smul,← pow_succ])
    obtain ⟨Q,hQ⟩ := geometric_half E P
    let R : (E.baseChange (AlgebraicClosure ℚ)).Point := Q
    have hr : R+R=P := hQ
    have diff : (2 : ℕ) • (T-f R)=0 := by
      rw [nsmul_sub,← map_nsmul,two_nsmul R,hr,sub_eq_zero]; exact hP.symm
    simpa using f.range.add_mem (lifts _ diff) (show f R ∈ f.range from ⟨R,rfl⟩)

end DyadicDescent
#print axioms DyadicDescent.dyadic_torsion_in_range

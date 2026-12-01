import TangentChartApproximation
import GeneralRestrictionQuartic
import Mathlib.FieldTheory.AlgebraicClosure

namespace DyadicDescent
open Polynomial

/-- In either exceptional affine fiber the local abscissa is already algebraic. -/
theorem exceptional_abscissa_algebraic {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b r x y : K) (u : V) (hd : a^2-4*b ≠ 0) (nr : r ≠ 0) (ny : y ≠ 0)
    (exc :
      (algebraMap K V r)^2*u^4-2*algebraMap K V a*algebraMap K V r*u^2+
        ((algebraMap K V a)^2-4*algebraMap K V b)=0 ∨
      algebraMap K V y*(algebraMap K V r*u^2-algebraMap K V a)=algebraMap K V x) :
    IsAlgebraic K u := by
  let j := algebraMap K V
  rcases exc with quartic | tangent
  · let p : Polynomial K := C (r^2)*X^4-C (2*a*r)*X^2+C (a^2-4*b)
    refine ⟨p,?_,?_⟩
    · intro h
      have e := congrArg (eval (0 : K)) h
      simp [p,hd] at e
    · simpa [p,map_ofNat] using quartic
  · have eq : u^2=j ((x/y+a)/r) := by
      rw [map_div₀,map_add,map_div₀]
      field_simp [(map_ne_zero j).mpr nr,(map_ne_zero j).mpr ny]
      linear_combination tangent
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [eq]
    exact isAlgebraic_algebraMap _


/-- Once the abscissa is algebraic, all three remaining affine coordinates are algebraic,
including at zeros of the tangent form. -/
theorem algebraic_tangent_chart_coordinates {K V : Type*} [Field K] [Field V] [CharZero V]
    [Algebra K V] (a b r X Y Z c : algebraicClosure K V) (u w s h : V)
    (hu : IsAlgebraic K u) (nr : (r : V) ≠ 0) (nc : (c : V) ≠ 0) (nb : (b : V) ≠ 0)
    (curve : (r : V)*w^2=(r : V)^2*u^4-2*(a : V)*(r : V)*u^2+((a : V)^2-4*(b : V)))
    (ev : conicPolar (b : V) (r : V) (X : V) (Y : V) (Z : V) ((r : V)*u^2-a) 1 w=c*s^2)
    (quad : 4*(b : V)*h^2=2*(c : V)*((X : V)*((r : V)*u^2-a)-4*(b : V)*Y)-(c : V)^2*s^2) :
    IsAlgebraic K w ∧ IsAlgebraic K s ∧ IsAlgebraic K h := by
  let U : algebraicClosure K V := ⟨u,mem_algebraicClosure_iff.mpr hu⟩
  have root (v : V) (d : algebraicClosure K V) (eq : v^2 = (d : V)) : IsAlgebraic K v := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [eq]
    exact mem_algebraicClosure_iff.mp d.property
  have two : ((2 : algebraicClosure K V) : V) = 2 := map_ofNat (algebraicClosure K V).val 2
  have four : ((4 : algebraicClosure K V) : V) = 4 := map_ofNat (algebraicClosure K V).val 4
  have hw := root w ((r^2*U^4-2*a*r*U^2+(a^2-4*b))/r) (by
    change w^2 = _ / (r : V)
    apply (eq_div_iff nr).mpr
    simp [U,two,four] <;> linear_combination curve)
  let W : algebraicClosure K V := ⟨w,mem_algebraicClosure_iff.mpr hw⟩
  have hs := root s ((X*(r*U^2-a)-4*b*Y-r*Z*W)/c) (by
    apply (eq_div_iff nc).mpr
    unfold conicPolar at ev
    simp [U,W,two,four] <;> linear_combination -ev)
  let S : algebraicClosure K V := ⟨s,mem_algebraicClosure_iff.mpr hs⟩
  refine ⟨hw,hs,root h ((2*c*(X*(r*U^2-a)-4*b*Y)-c^2*S^2)/(4*b)) ?_⟩
  apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : V) ≠ 0) nb)).mpr
  simp [U,S,two,four] <;> linear_combination quad


/-- An affine local tangent lift can be chosen with all coordinates algebraic over K. -/
theorem algebraize_affine_tangent_chart_preserving_regular {K V : Type} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : K) (nr : r ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (hd : a^2-4*b ≠ 0) (base : X^2=4*b*Y^2+r*Z^2)
    (u w s h : V) :
    let j := algebraMap K V
    let chart := fun U W S H : V =>
      j r*W^2=(j r)^2*U^4-2*j a*j r*U^2+((j a)^2-4*j b) ∧
      conicPolar (j b) (j r) (j X) (j Y) (j Z) (j r*U^2-j a) 1 W=j c*S^2 ∧
      S*H=j Y*(j r*U^2-j a)-j X ∧
      4*j b*H^2=2*j c*(j X*(j r*U^2-j a)-4*j b*j Y)-(j c)^2*S^2
    chart u w s h → ∃ U W S H : V, chart U W S H ∧ (s ≠ 0 → S ≠ 0) ∧ IsAlgebraic K U ∧
      IsAlgebraic K W ∧ IsAlgebraic K S ∧ IsAlgebraic K H := by
  intro j chart pt
  obtain ⟨cur,ev,cross,quad⟩ := pt
  have choose_abscissa : ∃ U W S H : V, chart U W S H ∧ (s ≠ 0 → S ≠ 0) ∧ IsAlgebraic K U := by
    by_cases exc : w=0 ∨ s=0
    · refine ⟨u,w,s,h,⟨cur,ev,cross,quad⟩,id,exceptional_abscissa_algebraic a b r X Y u hd nr ny ?_⟩
      rcases exc with hw|hs
      · exact Or.inl (by simpa [hw] using cur.symm)
      · exact Or.inr (sub_eq_zero.mp (by simpa [hs] using cross.symm))
    · obtain ⟨nw,ns⟩ := not_or.mp exc
      obtain ⟨q,W,S,_,nS,cq,eq⟩ := approximate_tangent_chart dense (j a) (j b) (j r)
        (j X) (j Y) (j Z) (j c) ((map_ne_zero j).mpr nr) ((map_ne_zero j).mpr nc)
        u w s nw ns cur ev
      have qb : (j X)^2=4*j b*(j Y)^2+j r*(j Z)^2 := by
        simpa [map_ofNat] using congrArg j base
      obtain ⟨H,h1,h2⟩ := (tangent_lift_quadrics (j b) (j r) (j X) (j Y) (j Z)
        (j r*(j q)^2-j a) 1 (j c) S qb ((map_ne_zero j).mpr nr) ((map_ne_zero j).mpr nz) nS).mp
        ⟨W,by linear_combination -cq,eq⟩
      exact ⟨j q,W,S,H,⟨cq,eq,by simpa using h1,by simpa using h2⟩,fun _ => nS,isAlgebraic_algebraMap q⟩
  obtain ⟨U,W,S,H,chart',reg,alg⟩ := choose_abscissa
  let k := algebraMap K (algebraicClosure K V)
  obtain ⟨cq,eq,ch,qh⟩ := chart'
  exact ⟨U,W,S,H,⟨cq,eq,ch,qh⟩,reg,alg,algebraic_tangent_chart_coordinates (k a) (k b) (k r)
    (k X) (k Y) (k Z) (k c) U W S H alg ((map_ne_zero j).mpr nr)
    ((map_ne_zero j).mpr nc) ((map_ne_zero j).mpr nb) cq eq qh⟩

theorem algebraize_affine_tangent_chart {K V : Type} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : K) (nr : r ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (hd : a^2-4*b ≠ 0) (base : X^2=4*b*Y^2+r*Z^2)
    (u w s h : V) :
    let j := algebraMap K V
    let chart := fun U W S H : V =>
      j r*W^2=(j r)^2*U^4-2*j a*j r*U^2+((j a)^2-4*j b) ∧
      conicPolar (j b) (j r) (j X) (j Y) (j Z) (j r*U^2-j a) 1 W=j c*S^2 ∧
      S*H=j Y*(j r*U^2-j a)-j X ∧
      4*j b*H^2=2*j c*(j X*(j r*U^2-j a)-4*j b*j Y)-(j c)^2*S^2
    chart u w s h → ∃ U W S H : V, chart U W S H ∧ IsAlgebraic K U ∧
      IsAlgebraic K W ∧ IsAlgebraic K S ∧ IsAlgebraic K H := by
  intro j chart pt
  obtain ⟨U,W,S,H,q,_,rest⟩ := algebraize_affine_tangent_chart_preserving_regular dense a b r X Y Z c nr nb nc ny nz hd base u w s h pt
  exact ⟨U,W,S,H,q,rest⟩

end DyadicDescent
#print axioms DyadicDescent.algebraize_affine_tangent_chart

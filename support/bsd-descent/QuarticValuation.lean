import QuarticShaMembership
import GeneralQuarticDescent
import Mathlib.RingTheory.Valuation.Basic

namespace DyadicDescent

/-- At an integral model with unit linear coefficient the abscissa has square valuation. -/
theorem square_valuation_of_abscissa {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (a b x y : K) (ha : v a ≤ 1) (hb : v b = 1)
    (hx : x ≠ 0) (eq : y^2 = x^3+a*x^2+b*x) : IsSquare (v x) := by
  have pos : 0 < v x := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx)
  have fac : y^2 = x*(x^2+a*x+b) := by rw [eq]; ring
  have val := congrArg v fac
  rw [map_pow,map_mul] at val
  rcases lt_trichotomy (v x) 1 with small|unit|large
  · have low : v (x^2+a*x) < v b := by
      rw [hb]; apply v.map_add_lt
      · rw [map_pow,pow_two]; exact (mul_le_of_le_one_left pos.le small.le).trans_lt small
      · rw [map_mul]; exact (mul_le_of_le_one_left pos.le ha).trans_lt small
    rw [v.map_add_eq_of_lt_right low,hb,mul_one] at val
    exact ⟨v y,by rw [←val,pow_two]⟩
  · rw [unit]; exact ⟨1,(one_mul _).symm⟩
  · have mid : v (a*x+b) < v (x^2) := by
      rw [map_pow,pow_two]; apply v.map_add_lt
      · rw [map_mul]; exact mul_lt_mul_of_pos_right (ha.trans_lt large) pos
      · rw [hb]; exact large.trans (lt_mul_of_one_lt_right pos large)
    rw [add_assoc,v.map_add_eq_of_lt_left mid,map_pow] at val
    refine ⟨v y / v x,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero pos.ne' pos.ne'),←pow_two,←val,pow_two]

theorem square_valuation_of_quartic {K Γ : Type*} [Field K] [CharZero K]
    [LinearOrderedCommGroupWithZero Γ] (ν : Valuation K Γ) (a b d : K)
    (ha : ν a ≤ 1) (hb : ν b = 1) (hd : d ≠ 0)
    (point : ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ d*w^2=d^2*u^4+a*d*u^2*v^2+b*v^4) :
    IsSquare (ν d) := by
  rcases (descent_quartic_iff a b d hd).mp point with ⟨t,ht⟩|⟨t,ht⟩|⟨x,y,t,hx,eq,xt⟩
  · exact ⟨ν t,by rw [←ht,map_pow,pow_two]⟩
  · have ne : t ≠ 0 := by rintro rfl; simp [ht] at hb
    have h := congrArg ν ht
    rw [hb,map_mul,map_pow] at h
    refine ⟨(ν t)⁻¹,?_⟩
    rw [←mul_inv_rev,←pow_two,←one_div,eq_div_iff (pow_ne_zero _ ((map_ne_zero ν).mpr ne))]
    exact h.symm
  · obtain ⟨s,hs⟩ := square_valuation_of_abscissa ν a b x y ha hb hx ((model_eq ..).mp eq)
    have ne : t ≠ 0 := by rintro rfl; simp [xt] at hx
    refine ⟨s/ν t,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero ((map_ne_zero ν).mpr ne) ((map_ne_zero ν).mpr ne)),
      ←hs,xt,map_mul,map_pow,pow_two]

open scoped WithZero in
open NumberField IsDedekindDomain in
theorem even_valuation_of_local_descent {K : Type} [Field K] [NumberField K]
    (a b r : K) (hr : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (ha : v.valuation K (-2*a) ≤ 1) (hb : v.valuation K (a^2-4*b) = 1)
    (sol : LocallySolubleQuartic (v.adicCompletion K) a b r) :
    Even (WithZero.log (v.valuation K r)) := by
  let V := v.adicCompletion K
  let j := algebraMap K V
  let ν : Valuation V ℤᵐ⁰ := Valued.v
  let _ : CharZero V := Algebra.charZero_of_charZero K _
  have agree (x : K) : ν (j x) = v.valuation K x := v.valuedAdicCompletion_eq_valuation' x
  obtain ⟨u,z,w,n,H⟩ := sol
  have sq := square_valuation_of_quartic ν (j (-2*a)) (j (a^2-4*b)) (j r)
    ((agree _).trans_le ha) ((agree _).trans hb) ((map_ne_zero j).mpr hr)
    ⟨u,z,w,n,by
      simp only [j,V,map_ofNat,map_pow,map_mul,map_sub,map_neg]
      linear_combination H⟩
  rw [agree] at sq
  obtain ⟨s,hs⟩ := sq
  have ns : s ≠ 0 := by rintro rfl; exact hr (by simpa using hs)
  exact ⟨WithZero.log s,by rw [hs,WithZero.log_mul ns ns]⟩

open NumberField IsDedekindDomain in
theorem odd_support_of_integral_descent {K : Type} [Field K] [NumberField K]
    (a b : 𝓞 K) (r : K) (hr : r ≠ 0) (v : HeightOneSpectrum (𝓞 K))
    (sol : LocallySolubleQuartic (v.adicCompletion K) (a : K) (b : K) r)
    (odd : ¬ Even (WithZero.log (v.valuation K r))) : a^2-4*b ∈ v.asIdeal := by
  by_contra h
  apply odd
  apply even_valuation_of_local_descent _ _ r hr v _ _ sol
  · simpa [map_ofNat] using v.valuation_le_one (K := K) (-2*a)
  · simpa [map_ofNat] using (v.valuation_eq_one_iff_notMem (K := K)).mpr h

end DyadicDescent
#print axioms DyadicDescent.square_valuation_of_abscissa
#print axioms DyadicDescent.square_valuation_of_quartic
#print axioms DyadicDescent.even_valuation_of_local_descent
#print axioms DyadicDescent.odd_support_of_integral_descent

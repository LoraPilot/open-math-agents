import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.Tactic

/-! The conductor-seven cubic order has no integral overorder of seven-power index. -/
noncomputable section
namespace DyadicDescent
open Polynomial
private abbrev f : ℤ[X] := C 1*X^3+C 7*X^2+C 14*X+C 7
private theorem deg : f.natDegree = 3 := natDegree_cubic (by decide : (1:ℤ) ≠ 0)
private theorem mon : f.Monic := by
  rw [Monic,leadingCoeff,deg]
  norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
private theorem eis : f.IsEisensteinAt (Ideal.span {(7:ℤ)}) := by
  constructor
  · rw [mon.leadingCoeff,Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [deg] at hn
    interval_cases n <;> norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,
      Ideal.mem_span_singleton]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

theorem seven_order_saturated {L : Type*} [Field L] [Algebra ℚ L] (B : PowerBasis ℚ L)
    (t : L) (root : t^3+t^2-2*t-1 = 0) (gen : B.gen = t-2)
    (z : L) (integral : IsIntegral ℤ z) (n : ℕ)
    (hz : (7:ℤ)^n • z ∈ Algebra.adjoin ℤ {B.gen}) :
    z ∈ Algebra.adjoin ℤ {B.gen} := by
  let : CharZero L := Algebra.charZero_of_charZero ℚ L
  have hp : Prime (7:ℤ) := by norm_num
  have hroot : aeval B.gen f = 0 := by
    simp [f,gen,map_ofNat]
    linear_combination root
  have hint : IsIntegral ℤ B.gen := ⟨f,mon,hroot⟩
  have irr := eis.irreducible ((Ideal.span_singleton_prime (by decide : (7:ℤ) ≠ 0)).mpr hp)
    mon.isPrimitive (by rw [deg]; decide)
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd hint hroot
  have assoc := Associated.mul_left (minpoly ℤ B.gen)
    (associated_one_iff_isUnit.mpr ((irr.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit ℤ B.gen)))
  have eq : f = minpoly ℤ B.gen := eq_of_monic_of_associated mon (minpoly.monic hint) (by simpa [← hq] using assoc)
  apply mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt hp hint integral hz
  rw [← eq]
  exact eis

end DyadicDescent
#print axioms DyadicDescent.seven_order_saturated

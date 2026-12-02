import ZeroJRamifiedLabels
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Quadratic reciprocity excludes forward ramification in the prime classes
five and seven modulo twelve at every odd residue degree. -/
namespace DyadicDescent
open IsLocalRing

theorem zero_j_forward_prime_support {K F : Type} {Γ R : Type*}
    [Field K] [Field F] [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) (ResidueField R)]
    [FiniteDimensional (ZMod p) (ResidueField R)]
    (degree : Odd (Module.finrank (ZMod p) (ResidueField R)))
    (bad : p % 12 = 5 ∨ p % 12 = 7) (three : IsUnit (3:R))
    (c r : K) (nc : c ≠ 0) (nr : r ≠ 0)
    (sol : LocallySolubleQuartic F (3*c) (3*c^2) r) :
    IsSquare (ν (algebraMap K F r)) := by
  by_contra odd
  obtain ⟨x,hx⟩ := quartic_ramified_unit_factor ν ints 3 _ _ c _ three nc nr
    (by simp [map_ofNat]) sol odd
  obtain ⟨k,hk⟩ := degree
  have eq : algebraMap (ZMod p) (ResidueField R) 3 = x*x := by simpa [map_ofNat] using hx
  have norm := congrArg (Algebra.norm (ZMod p)) eq
  rw [Algebra.norm_algebraMap,hk,pow_succ,pow_mul,map_mul] at norm
  have np : p ≠ 3 := by omega
  have n3 : (3 : ZMod p) ≠ 0 := by
    intro h
    apply (three.map (residue R)).ne_zero
    simpa [map_ofNat] using congrArg (algebraMap (ZMod p) (ResidueField R)) h
  have sq : IsSquare (3 : ZMod p) := by
    refine ⟨Algebra.norm (ZMod p) x / 3^k,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero _ n3) (pow_ne_zero _ n3)),←norm]
    rw [←pow_two,←pow_mul,←pow_mul,Nat.mul_comm k 2,mul_comm]
  rcases bad with h | h
  · have small := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3)
        (by omega) (by decide)).mp sq
    have mod3 : p % 3 = 2 := by omega
    rw [← ZMod.natCast_mod p 3,mod3] at small
    exact (by decide : ¬ IsSquare ((2:ℕ) : ZMod 3)) small
  · have small := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 3)
        (by omega) (by decide) np).mp sq
    have mod3 : p % 3 = 1 := by omega
    rw [← ZMod.natCast_mod p 3,mod3] at small
    exact small ⟨1,by norm_num⟩

end DyadicDescent
#print axioms DyadicDescent.zero_j_forward_prime_support

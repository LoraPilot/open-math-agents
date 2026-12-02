import ConductorSevenQuarticSupport
import ZeroJRamifiedLabels

/-! The forward label cannot ramify at seven when the residue degree is odd. -/
namespace DyadicDescent
open IsLocalRing
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_forward_unramified {K F : Type} {Γ R : Type*}
    [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R)
    [Algebra (ZMod 7) (ResidueField R)] [FiniteDimensional (ZMod 7) (ResidueField R)]
    (degree : Odd (Module.finrank (ZMod 7) (ResidueField R)))
    (t r : K) (h : t^3+t^2-2*t-1 = 0) (nr : r ≠ 0)
    (T : R) (lift : algebraMap R F T = algebraMap K F t)
    (sol : LocallySolubleQuartic F (3*t+1) (3*t^2+2*t-2) r) :
    IsSquare (ν (algebraMap K F r)) := by
  let B := 1+4*T+2*T^2
  have ht : T^3+T^2-2*T-1 = 0 := ints.hom_inj (by
    simpa [map_sub,map_add,map_mul,map_pow,map_ofNat,lift] using congrArg (algebraMap K F) h)
  have seven : (7 : ResidueField R) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap (ZMod 7) (ResidueField R)) (by decide : (7 : ZMod 7) = 0)
  have ram := congrArg (residue R) (seven_cubic_ramification T ht).2
  have root : residue R T = 2 := by
    apply sub_eq_zero.mp
    apply (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
    simpa [map_sub,map_pow,map_mul,map_neg,map_ofNat,seven] using ram
  have red : residue R B = algebraMap (ZMod 7) (ResidueField R) 3 := by
    simp only [B,map_add,map_mul,map_pow,map_one,map_ofNat,root]
    linear_combination 2*seven
  have nz : (3 : ZMod 7) ≠ 0 := by decide
  have unit := (residue_ne_zero_iff_isUnit B).mp (red ▸ (map_ne_zero _).mpr nz)
  have pi : t-2 ≠ 0 := by
    intro eq
    rw [sub_eq_zero.mp eq] at h
    norm_num at h
  have fac : 3*t^2+2*t-2 = (1+4*t+2*t^2)*(t-2)^2 := by
    linear_combination (6-2*t)*h
  by_contra odd
  obtain ⟨x,hx⟩ := quartic_ramified_unit_factor ν ints B _ _ (t-2) r unit pi nr
    (by rw [fac]; simp [B,map_add,map_mul,map_pow,map_ofNat,lift]) sol odd
  rw [red] at hx
  obtain ⟨k,hk⟩ := degree
  have norm := congrArg (Algebra.norm (ZMod 7)) hx
  rw [Algebra.norm_algebraMap,hk,pow_succ,pow_mul,map_mul] at norm
  have sq : IsSquare (3 : ZMod 7) := by
    refine ⟨Algebra.norm (ZMod 7) x / 3^k,?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero (pow_ne_zero _ nz) (pow_ne_zero _ nz)),
      ←norm,←pow_two,←pow_mul,←pow_mul,Nat.mul_comm k 2,mul_comm]
  exact (by decide : ¬ IsSquare (3 : ZMod 7)) sq

end DyadicDescent
#print axioms DyadicDescent.seven_forward_unramified

import ZeroJRamifiedLabels
import Mathlib.FieldTheory.Finite.Basic

/-! A dual label of odd valuation forces cubic roots of unity in the
residue field of odd characteristic away from three. -/
namespace DyadicDescent
open IsLocalRing

theorem zero_j_dual_three_dvd_residue_units {K F : Type} {Γ R : Type*}
    [Field K] [Field F] [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    [Fintype (ResidueField R)] (two : (2 : ResidueField R) ≠ 0) (three : IsUnit (3:R))
    (c s : K) (nc : c ≠ 0) (ns : s ≠ 0) (dual : LocallySolubleQuartic F (-6*c) (-3*c^2) s)
    (odd : ¬ IsSquare (ν (algebraMap K F s))) : 3 ∣ Fintype.card (ResidueField R) - 1 := by
  obtain ⟨x,hx⟩ := quartic_ramified_unit_factor ν ints (-3) _ _ c _ three.neg nc ns
    (by simp [map_ofNat]) dual odd
  simp only [map_neg,map_ofNat] at hx
  let w := (x-1)/2
  have eq : w^2+w+1=0 := by
    dsimp [w]
    field_simp [two]
    linear_combination -hx
  have nw : w ≠ 0 := by intro h; simp [h] at eq
  have n1 : w ≠ 1 := by
    intro h
    have nonzero := (three.map (residue R)).ne_zero
    rw [map_ofNat] at nonzero
    apply nonzero
    rw [h] at eq
    linear_combination eq
  have order : orderOf w = 3 := orderOf_eq_prime (by linear_combination (w-1)*eq) n1
  rw [←order]
  exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one w nw)

end DyadicDescent
#print axioms DyadicDescent.zero_j_dual_three_dvd_residue_units

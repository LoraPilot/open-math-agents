import ZeroJDualSquareclasses
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Valued.NormedValued

/-! The dual quartics excluded over the actual two-adic completion. -/
namespace DyadicDescent

theorem zero_j_two_adic_dual_exclusion (s t : ℚ_[2]) (ns : s ≠ 0) (nt : t ≠ 0) :
    let C := 6*s^2
    ∀ d ∈ ({5*t^2,15*t^2} : Set ℚ_[2]),
      ¬ LocallySolubleQuartic ℚ_[2] (-6*C) (-3*C^2) d := by
  let ν := NormedField.valuation (K := ℚ_[2])
  have ints : ν.Integers ℤ_[2] :=
    ⟨Subtype.coe_injective, fun x => x.property, fun x h => ⟨⟨x,h⟩,rfl⟩⟩
  let q : ℤ_[2] →+* ZMod 512 := PadicInt.toZModPow 9
  have unit : IsUnit (5 : ℤ_[2]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff (n := 5) |>.mpr (by decide))
  simpa only [map_ofNat,show (3:ℚ_[2])*5 = 15 by norm_num] using
    zero_j_dual_excluded_squareclasses ν ints q 6 5 unit (map_ofNat q 6) (map_ofNat q 5) s t ns nt

theorem zero_j_two_adic_dual_unit_test (s t : ℚ_[2]) (ns : s ≠ 0) (nt : t ≠ 0)
    (u : ℚ_[2]) (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 15) :
    let C := 6*s^2
    LocallySolubleQuartic ℚ_[2] (-6*C) (-3*C^2) (u*t^2) ↔ u = 1 ∨ u = 3 := by
  intro C
  have excluded := zero_j_two_adic_dual_exclusion s t ns nt
  constructor
  · intro sol
    rcases hu with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst u; exact (excluded _ (Or.inl rfl) sol).elim
    · subst u; exact (excluded _ (Or.inr rfl) sol).elim
  · rintro (rfl | rfl)
    · exact ⟨1,0,t,Or.inl one_ne_zero,by simp; ring⟩
    · refine ⟨0,1,4*C/t,Or.inr one_ne_zero,?_⟩
      simp only [Algebra.algebraMap_self,RingHom.id_apply]
      field_simp
      ring

end DyadicDescent
#print axioms DyadicDescent.zero_j_two_adic_dual_exclusion
#print axioms DyadicDescent.zero_j_two_adic_dual_unit_test

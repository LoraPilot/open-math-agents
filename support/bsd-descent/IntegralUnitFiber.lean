import Mathlib.RingTheory.ClassGroup.Basic

namespace DyadicDescent
open scoped nonZeroDivisors
open FractionalIdeal

theorem integral_unit_of_principal_eq_one {R K : Type*} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {x : Kˣ} (hx : toPrincipalIdeal R K x = 1) :
    ∃ u : Rˣ, Units.map (algebraMap R K : R →* K) u = x := by
  have lift (z : Kˣ) (hz : toPrincipalIdeal R K z = 1) :
      ∃ r : R, algebraMap R K r = z := by
    have h := mem_spanSingleton_self R⁰ (z : K)
    rw [← coe_toPrincipalIdeal, hz] at h
    exact (mem_one_iff R⁰).mp h
  obtain ⟨r, hr⟩ := lift x hx
  obtain ⟨s, hs⟩ := lift x⁻¹ (by rw [map_inv, hx, inv_one])
  have hrs : r * s = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hr, hs, map_one, Units.mul_inv]
  exact ⟨⟨r, s, hrs, (mul_comm s r).trans hrs⟩, Units.ext hr⟩

end DyadicDescent

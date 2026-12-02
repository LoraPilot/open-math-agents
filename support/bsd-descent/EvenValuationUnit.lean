import EvenFractionalIdeal
import Mathlib.RingTheory.DedekindDomain.SelmerGroup

/-! Principal ideal domains admit integral unit representatives for everywhere-even labels. -/
namespace DyadicDescent
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

theorem unit_times_square_of_even_valuations {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [IsPrincipalIdealRing R] [Field K] [Algebra R K] [IsFractionRing R K] (x : K) (nx : x ≠ 0)
    (even : ∀ v : HeightOneSpectrum R, Even (WithZero.log (v.valuation K x))) :
    ∃ (u : Rˣ) (z : K), x = algebraMap R K u * z^2 := by
  let I := spanSingleton R⁰ x
  have nI : I ≠ 0 := spanSingleton_ne_zero_iff.mpr nx
  let nd := IsLocalization.sec R⁰ x
  have denom : algebraMap R K (nd.2 : R) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.coe_ne_zero _)
  have frac : x = (algebraMap R K (nd.2 : R))⁻¹ * algebraMap R K nd.1 := by
    rw [mul_comm,← div_eq_mul_inv,eq_div_iff denom]
    exact IsLocalization.sec_spec R⁰ x
  have fac : I = spanSingleton R⁰ (algebraMap R K (nd.2 : R))⁻¹ *
      (Ideal.span {nd.1} : Ideal R) := by
    rw [coeIdeal_span_singleton,spanSingleton_mul_spanSingleton,← frac]
  have counts (v : HeightOneSpectrum R) : Even (count K v I) := by
    rw [count_well_defined K v nI fac]
    have h := even v
    let a := Units.mk0 x nx
    have eq := v.valuationOfNeZeroToFun_eq a
    change (↑(v.valuationOfNeZeroToFun a) : WithZero (Multiplicative ℤ)) = v.valuation K x at eq
    rw [← eq] at h
    change Even (-(↑((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {nd.1})).factors) : ℤ)
      - -(↑((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(nd.2 : R)})).factors) : ℤ)) at h
    obtain ⟨k,hk⟩ := h
    exact ⟨-k,by omega⟩
  obtain ⟨J,hJ⟩ := fractionalIdeal_square_of_even_counts nI counts
  let z := Submodule.IsPrincipal.generator (J : Submodule R K)
  have p : J = spanSingleton R⁰ z := eq_spanSingleton_of_principal J
  rw [p,spanSingleton_pow] at hJ
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp hJ
  refine ⟨u,z,?_⟩
  change (u:R) • z^2 = x at hu
  simpa only [Algebra.smul_def] using hu.symm

end DyadicDescent
#print axioms DyadicDescent.unit_times_square_of_even_valuations

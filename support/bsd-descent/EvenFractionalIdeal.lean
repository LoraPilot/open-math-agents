import Mathlib.RingTheory.DedekindDomain.Factorization

namespace DyadicDescent
open scoped nonZeroDivisors
open IsDedekindDomain FractionalIdeal

/-- Even prime multiplicities give an actual square root in the fractional ideals. -/
theorem fractionalIdeal_square_of_even_counts {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (he : ∀ v : HeightOneSpectrum R, Even (count K v I)) :
    ∃ J : FractionalIdeal R⁰ K, J ^ 2 = I := by
  classical
  let factor := fun v : HeightOneSpectrum R =>
    (v.asIdeal : FractionalIdeal R⁰ K) ^ (count K v I / 2)
  refine ⟨∏ᶠ v, factor v, ?_⟩
  have hf : Function.HasFiniteMulSupport factor := by
    have h := FractionalIdeal.finite_factors (K := K) I
    rw [Filter.eventually_cofinite] at h
    apply h.subset
    intro v hv hz
    exact hv (by simp [factor, hz])
  rw [finprod_pow hf]
  refine Eq.trans (finprod_congr (f := fun v => factor v ^ 2) (g := fun v =>
    (v.asIdeal : FractionalIdeal R⁰ K) ^ count K v I) ?_)
    (finprod_heightOneSpectrum_factorization' (K := K) (R := R) hI)
  intro v
  obtain ⟨k, hk⟩ := he v
  change ((v.asIdeal : FractionalIdeal R⁰ K) ^ (count K v I / 2)) ^ (2 : ℕ) = _
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  omega

end DyadicDescent
#print axioms DyadicDescent.fractionalIdeal_square_of_even_counts

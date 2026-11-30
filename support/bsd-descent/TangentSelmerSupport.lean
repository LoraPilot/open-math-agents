import Mathlib.RingTheory.DedekindDomain.SelmerGroup

import Mathlib.RingTheory.DedekindDomain.Factorization

namespace DyadicDescent
open IsDedekindDomain
open scoped WithZero
theorem squareclass_mem_selmer_of_even {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) (c : Kˣ)
    (good : ∀ p ∉ S, Even (WithZero.log (p.valuation K (c : K)))) :
    QuotientGroup.mk c ∈ selmerGroup (K := K) (S := S) (n := 2) := by
  intro p hp
  obtain ⟨m,hm⟩ := good p hp
  rw [←p.valuationOfNeZero_eq c] at hm
  have eq : p.valuationOfNeZero c = Multiplicative.ofAdd (m+m) := by exact hm
  erw [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Kˣ) (N := MonoidHom.range (powMonoidHom 2)),eq]
  have zero : QuotientGroup.mk (Multiplicative.ofAdd (m+m)) =
      (1 : Multiplicative ℤ ⧸ (AddSubgroup.zmultiples (2 : ℤ)).toSubgroup) := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨m,by change m*(2:ℤ)=m+m; ring⟩
  erw [zero,map_one]
theorem finite_tangent_bad_places {R : Type*} [CommRing R] [IsDedekindDomain R]
    (b r z : R) (nonzero : 2*b*r*z ≠ 0) :
    {p : HeightOneSpectrum R | 2*b*r*z ∈ p.asIdeal}.Finite := by
  have finite : {p : HeightOneSpectrum R | p.asIdeal ∣ Ideal.span {2*b*r*z}}.Finite :=
    Ideal.finite_factors (by simpa only [Submodule.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot] using nonzero)
  simpa only [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] using finite
end DyadicDescent
#print axioms DyadicDescent.squareclass_mem_selmer_of_even
#print axioms DyadicDescent.finite_tangent_bad_places

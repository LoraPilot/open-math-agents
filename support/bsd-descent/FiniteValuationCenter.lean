import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

import Mathlib.RingTheory.Valuation.Integral

namespace DyadicDescent
open NumberField IsDedekindDomain HeightOneSpectrum

/-- An integral valuation contracting a nonzero integer determines the actual
finite place on the upstairs number field, up to equivalence of valuations. -/
theorem finite_place_of_bounded_valuation {L Γ : Type*} [Field L] [NumberField L]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation L Γ)
    (bound : ∀ a : 𝓞 L, u (a : L) ≤ 1) (small : ∃ a : 𝓞 L, a ≠ 0 ∧ u (a : L) < 1) :
    ∃ w : HeightOneSpectrum (𝓞 L), (w.valuation L).IsEquiv u := by
  let f := (algebraMap (𝓞 L) L).codRestrict u.valuationSubring.toSubring bound
  let I := (IsLocalRing.maximalIdeal u.valuationSubring).comap f
  have mem (a : 𝓞 L) : a ∈ I ↔ u (a : L) < 1 := u.mem_maximalIdeal_iff
  obtain ⟨a, ha, hs⟩ := small
  have hI : I ≠ ⊥ := fun h => ha (Ideal.mem_bot.mp (h ▸ (mem a).mpr hs))
  let w : HeightOneSpectrum (𝓞 L) := ⟨I, inferInstanceAs (Ideal.IsPrime
    ((IsLocalRing.maximalIdeal u.valuationSubring).comap f)), hI⟩
  refine ⟨w, (Valuation.isEquiv_iff_valuationSubring _ _).mpr ?_⟩
  rw [← valuationSubringAtPrime_eq_valuationSubring]
  apply ValuationSubring.eq_of_le_of_ne_top
  · rw [valuationSubringAtPrime_eq_valuationSubring]
    intro x hx
    obtain ⟨n,d,eq⟩ := exists_primeCompl_mul_eq_of_integer w x hx
    have unit : u (d.val : L) = 1 :=
      le_antisymm (bound _) (not_lt.mp (fun h => d.prop ((mem _).mpr h)))
    have eq' := congrArg u eq
    rw [map_mul] at eq'
    change u x * u (d.val : L) = u (n : L) at eq'
    simpa [Valuation.mem_valuationSubring_iff, ← eq', unit] using bound n
  · intro h
    have invmem : (a : L)⁻¹ ∈ u.valuationSubring := h ▸ trivial
    have pos : 0 < u (a : L) := pos_iff_ne_zero.mpr (by simp [ha])
    have := (u.mem_valuationSubring_iff _).mp invmem
    rw [map_inv₀] at this
    exact (not_lt_of_ge ((inv_le_one₀ pos).mp this)) hs

/-- Every nontrivial valuation of a number field induces an adic place. -/
theorem finite_place_of_nontrivial_valuation {L Γ : Type*} [Field L] [NumberField L]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation L Γ) (hu : u.IsNontrivial) :
    ∃ w : HeightOneSpectrum (𝓞 L), (w.valuation L).IsEquiv u := by
  have bound (a : 𝓞 L) : u (a : L) ≤ 1 :=
    (Valuation.integer.integers u).isIntegral_iff_v_le_one.mp
      ((show IsIntegral ℤ (a : L) from a.property).tower_top (A := u.integer))
  apply finite_place_of_bounded_valuation u bound
  obtain ⟨x,hx,hs⟩ := hu.exists_lt_one
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have hb' : (b : L) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero hb)
  have eq : (a : L) = x * (b : L) := (div_eq_iff hb').mp hab
  refine ⟨a, ?_, ?_⟩
  · intro h
    simp [h, hx, hb'] at eq
  · rw [eq, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hs (bound b)

end DyadicDescent
#print axioms DyadicDescent.finite_place_of_bounded_valuation
#print axioms DyadicDescent.finite_place_of_nontrivial_valuation

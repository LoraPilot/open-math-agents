import CompletedIntegerResidue
import ConductorSevenOrderSaturation
import ConductorSevenRamified

/-! Every everywhere locally soluble forward label is unramified at the finite places. -/
namespace DyadicDescent
open NumberField IsDedekindDomain IsLocalRing
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_forward_even {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (T : 𝓞 L) (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2)
    (x : L) (nx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L))
    (sol : LocallySolubleQuartic (v.adicCompletion L) (3*(T:L)+1) (3*(T:L)^2+2*(T:L)-2) x) :
    Even (WithZero.log (v.valuation L x)) := by
  classical
  have hr : T^3+T^2-2*T-1 = 0 := by apply Subtype.ext; exact root
  by_cases hv : (7 : 𝓞 L) ∈ v.asIdeal
  · obtain ⟨norm,prime,cube⟩ := seven_integer_prime B T root gen
    have ram := (seven_cubic_ramification T hr).2
    have pi : T-2 ∈ v.asIdeal := v.isPrime.mem_of_pow_mem 3 (ram ▸ v.asIdeal.mul_mem_right _ (v.asIdeal.neg_mem hv))
    have equal : Ideal.span {T-2} = v.asIdeal := by
      have nb : Ideal.span {T-2} ≠ ⊥ := by intro h; rw [h,Ideal.absNorm_bot] at norm; contradiction
      exact (prime.isMaximal nb).eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr pi)
    let A := v.adicCompletionIntegers L
    let F := v.adicCompletion L
    let : CharZero F := Algebra.charZero_of_charZero L _
    obtain ⟨e⟩ := completed_residue_equiv (K := L) v
    have count : Nat.card (ResidueField A) = 7 := by
      rw [Nat.card_congr e.toEquiv]
      change Ideal.absNorm v.asIdeal = 7
      rwa [← equal]
    let : Finite (ResidueField A) := Nat.finite_of_card_ne_zero (count ▸ by decide)
    let : Fintype (ResidueField A) := Fintype.ofFinite _
    let iso := ZMod.ringEquivOfPrime (ResidueField A) (by decide : Nat.Prime 7)
      (by rwa [Fintype.card_eq_nat_card])
    let : Algebra (ZMod 7) (ResidueField A) := iso.toRingHom.toAlgebra
    let lin : ZMod 7 ≃ₗ[ZMod 7] ResidueField A :=
      (AlgEquiv.ofRingEquiv (f := iso) (by intro r; simp [RingHom.algebraMap_toAlgebra])).toLinearEquiv
    let : FiniteDimensional (ZMod 7) (ResidueField A) := Module.Finite.equiv lin
    have odd : Odd (Module.finrank (ZMod 7) (ResidueField A)) := by rw [← lin.finrank_eq,Module.finrank_self]; decide
    obtain ⟨z,hz⟩ := seven_forward_unramified Valued.v
      (HeightOneSpectrum.adicCompletionIntegers.integers L v) odd _ _ root nx
      (algebraMap (𝓞 L) A T) rfl sol
    have agree : Valued.v (algebraMap L F x) = v.valuation L x := v.valuedAdicCompletion_eq_valuation' x
    rw [agree] at hz
    have nz : z ≠ 0 := by rintro rfl; simpa [nx] using hz
    exact ⟨WithZero.log z,by rw [hz,WithZero.log_mul nz nz]⟩
  · apply seven_cubic_quartic_support T hr x nx v hv
    exact Or.inl sol

end DyadicDescent
#print axioms DyadicDescent.seven_forward_even

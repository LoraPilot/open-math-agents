import CompletedIntegerResidue
import ConductorSevenOrderSaturation
import ConductorSevenLocalReduction

/-! The forward label t+1 fails the local quartic at the prime above seven. -/
namespace DyadicDescent
open NumberField IsDedekindDomain Polynomial

theorem seven_forward_unit_excluded {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (T : 𝓞 L) (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2) :
    ∃ v : HeightOneSpectrum (𝓞 L), v.asIdeal = Ideal.span {T-2} ∧
      ¬ LocallySolubleQuartic (v.adicCompletion L) (3*(T:L)+1)
        (3*(T:L)^2+2*(T:L)-2) ((T:L)+1) := by
  let J : Ideal (𝓞 L) := Ideal.span {T-2}
  obtain ⟨norm,prime,cube⟩ := seven_integer_prime B T root gen
  have nb : J ≠ ⊥ := by
    intro h
    change Ideal.absNorm J = 7 at norm
    rw [h,Ideal.absNorm_bot] at norm
    contradiction
  let v : HeightOneSpectrum (𝓞 L) := ⟨J,prime,nb⟩
  refine ⟨v,rfl,?_⟩
  let A := v.adicCompletionIntegers L
  let F := v.adicCompletion L
  let : CharZero F := Algebra.charZero_of_charZero L _
  let j := algebraMap (𝓞 L) A
  let I : Ideal ((ZMod 7)[X]) := Ideal.span {X^3}
  let m := Ideal.Quotient.mk I
  obtain ⟨g,hg⟩ := seven_completed_integers_reduction B T root gen
  let G := g.comp (algebraMap (𝓞 L) (AdicCompletion J (𝓞 L)))
  have GT : G T = m (2+X) := hg
  have zero : (7 : (ZMod 7)[X] ⧸ I) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (m.comp (Polynomial.C : ZMod 7 →+* (ZMod 7)[X]))
      (by decide : (7 : ZMod 7) = 0)
  have ker : v.asIdeal^3 ≤ RingHom.ker G := by
    change J^3 ≤ _
    rw [cube,Ideal.span_singleton_le_iff_mem]
    change G 7 = 0
    rw [map_ofNat,zero]
  let h := Ideal.Quotient.lift (v.asIdeal^3) G (fun x hx => ker hx)
  obtain ⟨q,hq⟩ := completed_integer_residue (K := L) v 3
  have rt : (h.comp q) (j T) = m (2+X) := by
    change h (q (algebraMap (𝓞 L) A T)) = _
    rw [hq]
    exact GT
  have hr : T^3+T^2-2*T-1 = 0 := by apply Subtype.ext; exact root
  have inv : (T+1)*(2-T^2) = 1 := by linear_combination -hr
  have u : IsUnit (T+1) := ⟨⟨_,_,inv,(mul_comm _ _).trans inv⟩,rfl⟩
  have unit : IsUnit (j T+1) := by simpa only [map_add,map_one] using u.map j
  have exc := seven_local_unit_exclusion Valued.v
    (HeightOneSpectrum.adicCompletionIntegers.integers L v) (h.comp q) (j T) rt unit
  have agree : algebraMap (v.adicCompletionIntegers L) (v.adicCompletion L) (j T) = algebraMap L (v.adicCompletion L) (T:L) := rfl
  simpa only [LocallySolubleQuartic,Algebra.algebraMap_self,RingHom.id_apply,map_add,map_sub,
    map_mul,map_pow,map_one,map_ofNat,agree] using exc

end DyadicDescent
#print axioms DyadicDescent.seven_forward_unit_excluded

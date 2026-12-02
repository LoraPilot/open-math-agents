import ConductorSevenEvenDual
import ConductorSevenCorrectionOrder
import ConductorSevenTranslateQuartic
import RealEmbeddingQuartic
import ConductorSevenQuarticSupport

/-! The dual persistent quartic is excluded by translating the label at the ramified prime. -/
namespace DyadicDescent
open NumberField IsDedekindDomain

theorem seven_no_persistent_dual {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : Module.finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2)
    (S : ℕ → (descentModel (-2*(3*(T:L)+1))
      ((3*(T:L)+1)^2-4*(3*(T:L)^2+2*(T:L)-2))).tateShafarevich) :
    ¬ PersistentQuartic (-2*(3*(T:L)+1)) ((3*(T:L)+1)^2-4*(3*(T:L)^2+2*(T:L)-2)) S := by
  classical
  rintro ⟨x,nx,inf,fin,fail,_⟩
  let d := ((T:L)-2)*((T:L)+1)
  have nd : d ≠ 0 := by
    apply mul_ne_zero
    · intro h; rw [sub_eq_zero.mp h] at root; norm_num at root
    · intro h; rw [show (T:L) = -1 by linear_combination h] at root; norm_num at root
  have hr : T^3+T^2-2*T-1 = 0 := by apply Subtype.ext; exact root
  let J : Ideal (𝓞 L) := Ideal.span {T-2}
  obtain ⟨norm,prime,_⟩ := seven_integer_prime B T root gen
  have nb : J ≠ ⊥ := by
    intro h; change Ideal.absNorm J = 7 at norm; rw [h,Ideal.absNorm_bot] at norm; contradiction
  let p : HeightOneSpectrum (𝓞 L) := ⟨J,prime,nb⟩
  have away (v : HeightOneSpectrum (𝓞 L)) (ne : v ≠ p) :
      Even (WithZero.log (v.valuation L x)) := by
    apply seven_cubic_quartic_support T hr x nx v
    · intro hv
      have ram := (seven_cubic_ramification T hr).2
      have mem : T-2 ∈ v.asIdeal := v.isPrime.mem_of_pow_mem 3
        (ram ▸ v.asIdeal.mul_mem_right _ (v.asIdeal.neg_mem hv))
      apply ne
      apply HeightOneSpectrum.ext
      exact ((prime.isMaximal nb).eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr mem)).symm
    · exact Or.inr (fin v)
  have real (e : L →ₐ[ℚ] ℝ) := quartic_at_real_embedding _ _ _ inf e
  apply fail
  by_cases ep : Even (WithZero.log (p.valuation L x))
  · apply seven_even_dual_soluble B degree T root gen x nx
    · intro v; by_cases h : v = p
      · simpa [h] using ep
      · exact away v h
    · intro e; simpa only [map_neg,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using real e
  · have even (v : HeightOneSpectrum (𝓞 L)) : Even (WithZero.log (v.valuation L (x*d))) := by
      rw [map_mul,WithZero.log_mul ((v.valuation L).ne_zero_iff.mpr nx) ((v.valuation L).ne_zero_iff.mpr nd)]
      have ord := seven_dual_correction_order B T root gen v
      change WithZero.log (v.valuation L d) = _ at ord
      rw [ord]
      split_ifs with h
      · have eq : v = p := HeightOneSpectrum.ext h
        subst v
        rw [Int.even_iff] at ep ⊢
        omega
      · simpa using away v (fun eq => h (eq ▸ rfl))
    have global := seven_even_dual_soluble B degree T root gen (x*d) (mul_ne_zero nx nd) even (fun e => by
      have rt := congrArg e root
      simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_zero] at rt
      have orig := real e
      simp only [map_neg,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at orig
      simpa only [d,map_mul,map_sub,map_add,map_one,map_ofNat] using
        seven_dual_translate (e (T:L)) (e x) rt ((map_ne_zero e).mpr nx) orig)
    have back := seven_dual_translate (T:L) (x*d) root (mul_ne_zero nx nd) global
    apply (locallySolubleQuartic_mul_square _ _ _ _ nd).mp
    simpa only [d,pow_two,mul_assoc] using back

end DyadicDescent
#print axioms DyadicDescent.seven_no_persistent_dual

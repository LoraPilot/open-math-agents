import EvenValuationUnit
import ConductorSevenClassNumber
import ConductorSevenUnitClasses
import ConductorSevenForwardUnits

/-! Locally soluble forward labels of even valuation are squares in the conductor-seven cubic. -/
namespace DyadicDescent
open NumberField IsDedekindDomain

theorem seven_even_forward_square {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : Module.finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2)
    (x : L) (nx : x ≠ 0) (even : ∀ v : HeightOneSpectrum (𝓞 L), Even (WithZero.log (v.valuation L x)))
    (real : ∀ e : L →ₐ[ℚ] ℝ, LocallySolubleQuartic ℝ (3*e (T:L)+1)
      (3*(e (T:L))^2+2*e (T:L)-2) (e x))
    (finite : ∀ v : HeightOneSpectrum (𝓞 L), LocallySolubleQuartic (v.adicCompletion L)
      (3*(T:L)+1) (3*(T:L)^2+2*(T:L)-2) x) : IsSquare x := by
  let : IsPrincipalIdealRing (𝓞 L) := classNumber_eq_one_iff.mp (seven_cubic_class_number B degree T root gen)
  obtain ⟨u,z,hz⟩ := unit_times_square_of_even_valuations x nx even
  obtain ⟨s,i,j,w,hw⟩ := seven_unit_class_representatives degree B T root gen u
  let d : L := (if s then -1 else 1)*(if i then (T:L) else 1)*(if j then (T:L)+1 else 1)
  let c := algebraMap (𝓞 L) L (w : 𝓞 L)*z
  have fac : x = d*c^2 := by
    rw [hz,hw]
    cases s <;> cases i <;> cases j <;> simp [d,c,map_mul,map_pow] <;> ring
  have nz : d ≠ 0 ∧ c ≠ 0 := by
    constructor <;> intro h <;> apply nx <;> simp [fac,h]
  have one : d = 1 := by
    apply seven_forward_signed_units B T root gen d nz.1
    · cases s <;> cases i <;> cases j <;> simp [d]
    · intro e
      apply (locallySolubleQuartic_mul_square _ _ _ _ ((map_ne_zero e).mpr nz.2)).mp
      simpa only [fac,map_mul,map_pow] using real e
    · intro v
      exact (locallySolubleQuartic_mul_square _ _ _ _ nz.2).mp (fac ▸ finite v)
  exact ⟨c,by rw [fac,one,one_mul,pow_two]⟩

end DyadicDescent
#print axioms DyadicDescent.seven_even_forward_square

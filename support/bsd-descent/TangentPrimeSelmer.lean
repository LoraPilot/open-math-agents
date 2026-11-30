import TangentValuation
import TangentSelmerSupport
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace DyadicDescent
open NumberField IsDedekindDomain
open scoped WithZero

/-- Outside the primes dividing 2brz, a local point on the lift forces even twist order. -/
theorem even_order_of_tangent_lift {K : Type} [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 K)) (a b r x y z : 𝓞 K) (c : K) (hc : c ≠ 0)
    (base : x^2=4*b*y^2+r*z^2) (good : 2*b*r*z ∉ p.asIdeal)
    (u v s h : p.adicCompletion K) (nonzero : u ≠ 0 ∨ v ≠ 0)
    (cross : let j := algebraMap (𝓞 K) (p.adicCompletion K)
             s*h=j y*(j r*u^2-j a*v^2)-j x*v^2)
    (quad : let j := algebraMap (𝓞 K) (p.adicCompletion K)
            let C := algebraMap K (p.adicCompletion K) c
            j (4*b)*h^2=2*C*(j x*(j r*u^2-j a*v^2)-j (4*b*y)*v^2)-C^2*s^2) :
    Even (WithZero.log (p.valuation K c)) := by
  let F := p.adicCompletion K
  let O := ↥(p.adicCompletionIntegers K)
  let j := algebraMap (𝓞 K) O
  let ν : Valuation F ℤᵐ⁰ := Valued.v
  let _ : CharZero F := Algebra.charZero_of_charZero K _
  have ints : ν.Integers O := HeightOneSpectrum.adicCompletionIntegers.integers K p
  have unit (t : 𝓞 K) (nt : t ∉ p.asIdeal) : IsUnit (j t) := by
    apply ints.isUnit_iff_valuation_eq_one.mpr
    exact (p.valuedAdicCompletion_eq_valuation t).trans ((p.valuation_eq_one_iff_notMem (K := K)).mpr nt)
  have prime := p.isPrime
  rw [prime.mul_mem_iff_mem_or_mem,prime.mul_mem_iff_mem_or_mem,prime.mul_mem_iff_mem_or_mem] at good
  push Not at good
  have tower (t : 𝓞 K) : algebraMap O F (j t)=algebraMap (𝓞 K) F t := rfl
  have eq := square_valuation_of_tangent_lift ν ints (j a) (j b) (j r) (j x) (j y) (j z)
    (by simpa [map_ofNat] using unit 2 good.1.1.1) (unit b good.1.1.2) (unit r good.1.2) (unit z good.2)
    (by simpa [map_ofNat] using congrArg j base) (algebraMap K F c) u v s h nonzero cross
    (by simpa only [map_mul,map_ofNat,tower] using quad)
  change IsSquare (Valued.v (algebraMap K F c)) at eq
  have agree : Valued.v (algebraMap K F c)=p.valuation K c := p.valuedAdicCompletion_eq_valuation' c
  rw [agree] at eq
  obtain ⟨d,hd⟩ := eq
  have nd : d ≠ 0 := by rintro rfl; exact hc (by simpa using hd)
  exact ⟨WithZero.log d,by rw [hd,WithZero.log_mul nd nd]⟩

/-- A locally soluble twist belongs to the squareclass Selmer group away from 2brz. -/
theorem tangent_twist_mem_selmer {K : Type} [Field K] [NumberField K]
    (a b r x y z : 𝓞 K) (c : Kˣ) (base : x^2=4*b*y^2+r*z^2)
    (localLift : ∀ p : HeightOneSpectrum (𝓞 K),
      let F := p.adicCompletion K
      let j := algebraMap (𝓞 K) F
      let C := algebraMap K F (c : K)
      ∃ u v s h : F, (u ≠ 0 ∨ v ≠ 0) ∧
        s*h=j y*(j r*u^2-j a*v^2)-j x*v^2 ∧
        j (4*b)*h^2=2*C*(j x*(j r*u^2-j a*v^2)-j (4*b*y)*v^2)-C^2*s^2) :
    QuotientGroup.mk c ∈ selmerGroup (K := K)
      (S := {p : HeightOneSpectrum (𝓞 K) | 2*b*r*z ∈ p.asIdeal}) (n := 2) := by
  apply squareclass_mem_selmer_of_even
  intro p hp
  obtain ⟨u,v,s,h,n,cross,quad⟩ := localLift p
  exact even_order_of_tangent_lift p a b r x y z c c.ne_zero base hp u v s h n cross quad

end DyadicDescent
#print axioms DyadicDescent.even_order_of_tangent_lift
#print axioms DyadicDescent.tangent_twist_mem_selmer

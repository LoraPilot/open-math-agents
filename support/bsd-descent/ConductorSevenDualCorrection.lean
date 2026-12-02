import ConductorSevenQuarticSupport
import GeneralQuarticClass

/-! A rational two-torsion abscissa changes the parity of the dual descent
label without changing its cohomology class. -/
namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem seven_dual_product_quartic {K : Type} [Field K] [CharZero K]
    (t r : K) (h : t^3+t^2-2*t-1 = 0) :
    let a := 3*t+1
    let b := 3*t^2+2*t-2
    let d := (t-2)*(t+1)
    LocallySolubleQuartic K (-2*a) (a^2-4*b) (r*(r*d)) := by
  intro a b d
  refine ⟨2,r,0,Or.inl (by norm_num),?_⟩
  have root : d^2+a*d+b = 0 := by
    dsimp [a,b,d]
    linear_combination t*h
  change r*(r*d)*0^2 = (r*(r*d))^2*2^4-2*(-2*a)*(r*(r*d))*2^2*r^2+
    ((-2*a)^2-4*(a^2-4*b))*r^4
  linear_combination -16*r^4*root

theorem seven_dual_correction_class {K : Type} [Field K] [CharZero K]
    (t r : K) (h : t^3+t^2-2*t-1 = 0)
    (u v : AlgebraicClosure K) (nu : u ≠ 0) (nv : v ≠ 0) :
    let a := -2*(3*t+1)
    let b := (3*t+1)^2-4*(3*t^2+2*t-2)
    let s := r*((t-2)*(t+1))
    ∀ (hb : b ≠ 0) (hd : a^2-4*b ≠ 0),
      u^2 = algebraMap K _ r → v^2 = algebraMap K _ s →
      ∀ (z q : cocycles (descentModel a b).galoisRepresentation 1)
        (T : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0),
        (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          if g.toAlgHom u = u then 0 else Point.some 0 0 T) →
        (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ q g =
          if g.toAlgHom v = v then 0 else Point.some 0 0 T) →
        π _ 1 z = π _ 1 q := by
  intro a b s hb hd hu hv z q T hz hq
  exact (quadratic_classes_eq_iff_product_quartic a b r s hb hd u v nu nv hu hv z q T hz hq).mpr
    (seven_dual_product_quartic t r h)

open NumberField IsDedekindDomain in
theorem seven_dual_correction_valuation {K : Type} [Field K] [NumberField K]
    (t : 𝓞 K) (h : t^3+t^2-2*t-1 = 0) (v : HeightOneSpectrum (𝓞 K)) :
    3 * WithZero.log (v.valuation K (((t : K)-2)*((t : K)+1))) =
      WithZero.log (v.valuation K 7) := by
  let d : 𝓞 K := (t-2)*(t+1)
  let u : 𝓞 K := -((t-1)^2*(t+1)^3)
  obtain ⟨unit,ram⟩ := seven_cubic_ramification t h
  have inv : (t+1)*(2-t^2) = 1 := by linear_combination -h
  have plus : IsUnit (t+1) := ⟨⟨t+1,2-t^2,inv,(mul_comm _ _).trans inv⟩,rfl⟩
  have hu : IsUnit u := ((unit.pow 2).mul (plus.pow 3)).neg
  have vu : v.valuation K (u : K) = 1 := (v.valuation_eq_one_iff_notMem (K := K)).mpr
    (fun mem => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem mem hu))
  have eq : d^3 = 7*u := by
    dsimp [d,u]
    rw [mul_pow,ram]
    ring
  have fieldEq : (((t : K)-2)*((t : K)+1))^3 = 7*(u : K) := by
    simpa only [d,map_pow,map_mul,map_sub,map_add,map_ofNat,map_one] using
      congrArg (algebraMap (𝓞 K) K) eq
  have val := congrArg (v.valuation K) fieldEq
  rw [map_pow,map_mul (v.valuation K) (7 : K),vu,mul_one] at val
  have logs := congrArg WithZero.log val
  rw [WithZero.log_pow] at logs
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using logs

end DyadicDescent
#print axioms DyadicDescent.seven_dual_correction_class
#print axioms DyadicDescent.seven_dual_correction_valuation

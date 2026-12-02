import QuarticValuation
import DivisionRootVariableChange

/-! Local support for the two descent quartics of y² = x³ + x² − 2x − 1
over its cyclic cubic root field. -/
namespace DyadicDescent
open WeierstrassCurve NumberField IsDedekindDomain

theorem seven_cubic_root_model {K : Type} [Field K] (t : K) (h : t^3+t^2-2*t-1 = 0) :
    (⟨1,t,0,0⟩ : VariableChange K) • (⟨0,1,0,-2,-1⟩ : Affine K) =
      descentModel (3*t+1) (3*t^2+2*t-2) := by
  rw [variableChange_def]
  ext <;> simp [descentModel] <;> first | (solve | ring) | linear_combination h

/-- The factor 7 in the support bound is a cube up to an explicit unit. -/
theorem seven_cubic_ramification {R : Type*} [CommRing R] (t : R)
    (h : t^3+t^2-2*t-1 = 0) :
    IsUnit (t-1) ∧ (t-2)^3 = -7*(t-1)^2 := by
  have inv : (t-1)*(t^2+2*t) = 1 := by linear_combination h
  exact ⟨⟨⟨t-1,t^2+2*t,inv,(mul_comm _ _).trans inv⟩,rfl⟩,by linear_combination h⟩

theorem seven_cubic_quartic_support {K : Type} [Field K] [NumberField K]
    (t : 𝓞 K) (h : t^3+t^2-2*t-1 = 0) (r : K) (nr : r ≠ 0)
    (v : HeightOneSpectrum (𝓞 K)) (away : (7 : 𝓞 K) ∉ v.asIdeal) :
    let a : 𝓞 K := 3*t+1
    let b : 𝓞 K := 3*t^2+2*t-2
    (LocallySolubleQuartic (v.adicCompletion K) (a : K) (b : K) r ∨
      LocallySolubleQuartic (v.adicCompletion K) (-2*(a : K)) ((a : K)^2-4*(b : K)) r) →
      Even (WithZero.log (v.valuation K r)) := by
  intro a b sol
  have hb : b ∉ v.asIdeal := by
    intro bad
    apply away
    have eq : (-3+t+2*t^2)*b = 7 := by dsimp [b]; linear_combination (6*t+1)*h
    exact eq ▸ v.asIdeal.mul_mem_left _ bad
  have hd : a^2-4*b ∉ v.asIdeal := by
    intro bad
    apply away
    have eq : (1+t+t^2)*(a^2-4*b) = 7 := by dsimp [a,b]; linear_combination (-3*t-2)*h
    exact eq ▸ v.asIdeal.mul_mem_left _ bad
  rcases sol with forward | dual
  · exact Classical.byContradiction fun odd => hd (odd_support_of_integral_descent a b r nr v forward odd)
  · let A : K := -(a : K)/2
    let B : K := (A^2-(b : K))/4
    have ca : -2*A = (a : K) := by dsimp [A]; ring
    have cb : A^2-4*B = (b : K) := by dsimp [B]; ring
    apply even_valuation_of_local_descent A B r nr v
    · rw [ca]; exact v.valuation_le_one a
    · rw [cb]; exact (v.valuation_eq_one_iff_notMem (K := K)).mpr hb
    · obtain ⟨u,z,w,n,H⟩ := dual
      let V := v.adicCompletion K
      let : CharZero V := Algebra.charZero_of_charZero K _
      refine ⟨u,2*z,w,n.imp_right (mul_ne_zero (by norm_num : (2 : V) ≠ 0)),?_⟩
      simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat] at H
      have ha := congrArg (algebraMap K V) ca
      have hb' := congrArg (algebraMap K V) cb
      simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat] at ha hb'
      linear_combination H - (4*(algebraMap K V r)*u^2*z^2)*ha -
        (16*z^4)*hb'

end DyadicDescent
#print axioms DyadicDescent.seven_cubic_quartic_support

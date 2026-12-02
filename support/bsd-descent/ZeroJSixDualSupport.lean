import ZeroJSignedDivisors
import QuarticValuation
import Mathlib.Data.Nat.Squarefree

/-! All everywhere soluble squarefree dual labels for parameter six have
rational points. -/
namespace DyadicDescent
open scoped WithZero

theorem zero_j_six_dual_global (d : ℤ) (nd : d ≠ 0) (sf : Squarefree d.natAbs)
    (realPoint : LocallySolubleQuartic ℝ (-36:ℚ) (-108) (d:ℚ))
    (finitePoint : ∀ (p : ℕ) [Fact p.Prime],
      LocallySolubleQuartic ℚ_[p] (-36:ℚ) (-108) (d:ℚ)) :
    (d = 1 ∨ d = 3) ∧ LocallySolubleQuartic ℚ (-36:ℚ) (-108) (d:ℚ) := by
  classical
  have support : d.natAbs ∣ 6 := by
    apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr nd) (by decide : 6 ≠ 0)).mp
    intro p
    have bd := sf.natFactorization_le_one p
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      by_cases divides : p ∣ 6
      · have := hp.factorization_pos_of_dvd (by decide : 6 ≠ 0) divides
        omega
      have away : ¬ p ∣ 1728 := fun h => divides (hp.dvd_of_dvd_pow
        (dvd_trans h (by decide : 1728 ∣ 6^6)))
      let ν := Padic.mulValuation (p := p)
      have val (n : ℤ) : ν (n:ℚ_[p]) = Int.padicValuation p n :=
        DFunLike.congr_fun Padic.comap_mulValuation_eq_int_padicValuation n
      have hi : ν (72:ℚ_[p]) ≤ 1 := (val 72).trans_le (Int.padicValuation_le_one _ _)
      have hu : ν (1728:ℚ_[p]) = 1 := (val 1728).trans (Int.padicValuation_eq_one_iff.mpr
        (by exact_mod_cast away))
      obtain ⟨u,v,w,h,eq⟩ := finitePoint p
      norm_num at eq
      have nz : (d:ℚ_[p]) ≠ 0 := by exact_mod_cast nd
      obtain ⟨z,hz⟩ := square_valuation_of_quartic ν 72 1728 d hi hu nz
        ⟨u,v,w,h,by linear_combination eq⟩
      have nZ : z ≠ 0 := by rintro rfl; simp [ν,nz] at hz
      have e := congrArg WithZero.log hz
      change WithZero.log (if (d:ℚ_[p]) = 0 then 0 else WithZero.exp (-(d:ℚ_[p]).valuation)) = WithZero.log (z*z) at e
      simp only [if_neg nz,WithZero.log_exp,
        WithZero.log_mul nZ nZ,Padic.valuation_intCast,padicValInt,←Nat.factorization_def _ hp] at e
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have dvd : d ∣ 6 := Int.natAbs_dvd_natAbs.mp support
  convert zero_j_signed_divisor_test 6 1 (by decide) (by decide) d dvd
    (by norm_num; exact realPoint) (by norm_num; exact finitePoint 2) using 1 <;> norm_num

end DyadicDescent
#print axioms DyadicDescent.zero_j_six_dual_global

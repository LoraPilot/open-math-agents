import ZeroJSignedDivisors
import QuarticValuation
import Mathlib.Data.Nat.Squarefree

/-! All everywhere soluble squarefree dual labels for parameter six have
rational points. -/
namespace DyadicDescent
open scoped WithZero

theorem squarefree_quartic_support_six (A B d : ℤ) (nd : d ≠ 0) (sf : Squarefree d.natAbs)
    (bad : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ B → p ∣ 6)
    (finitePoint : ∀ (p : ℕ) [Fact p.Prime], ∃ u v w : ℚ_[p], (u ≠ 0 ∨ v ≠ 0) ∧
      (d:ℚ_[p])*w^2 = (d:ℚ_[p])^2*u^4+(A:ℚ_[p])*d*u^2*v^2+(B:ℚ_[p])*v^4) :
    d.natAbs ∣ 6 := by
  classical
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr nd) (by decide : 6 ≠ 0)).mp
  intro p
  have bd := sf.natFactorization_le_one p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    by_cases divides : p ∣ 6
    · have := hp.factorization_pos_of_dvd (by decide : 6 ≠ 0) divides
      omega
    have away : ¬ (p:ℤ) ∣ B := fun h => divides (bad p hp h)
    let ν := Padic.mulValuation (p := p)
    have val (n : ℤ) : ν (n:ℚ_[p]) = Int.padicValuation p n :=
      DFunLike.congr_fun Padic.comap_mulValuation_eq_int_padicValuation n
    have hi : ν (A:ℚ_[p]) ≤ 1 := (val A).trans_le (Int.padicValuation_le_one _ _)
    have hu : ν (B:ℚ_[p]) = 1 := (val B).trans (Int.padicValuation_eq_one_iff.mpr
      away)
    obtain ⟨u,v,w,h,eq⟩ := finitePoint p
    have nz : (d:ℚ_[p]) ≠ 0 := by exact_mod_cast nd
    obtain ⟨z,hz⟩ := square_valuation_of_quartic ν A B d hi hu nz
      ⟨u,v,w,h,eq⟩
    have nZ : z ≠ 0 := by rintro rfl; simp [ν,nz] at hz
    have e := congrArg WithZero.log hz
    change WithZero.log (if (d:ℚ_[p]) = 0 then 0 else WithZero.exp (-(d:ℚ_[p]).valuation)) = WithZero.log (z*z) at e
    simp only [if_neg nz,WithZero.log_exp,
      WithZero.log_mul nZ nZ,Padic.valuation_intCast,padicValInt,←Nat.factorization_def _ hp] at e
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem zero_j_six_dual_global (d : ℤ) (nd : d ≠ 0) (sf : Squarefree d.natAbs)
    (realPoint : LocallySolubleQuartic ℝ (-36:ℚ) (-108) (d:ℚ))
    (finitePoint : ∀ (p : ℕ) [Fact p.Prime],
      LocallySolubleQuartic ℚ_[p] (-36:ℚ) (-108) (d:ℚ)) :
    (d = 1 ∨ d = 3) ∧ LocallySolubleQuartic ℚ (-36:ℚ) (-108) (d:ℚ) := by
  have support := squarefree_quartic_support_six 72 1728 d nd sf (by
    intro p hp h
    exact hp.dvd_of_dvd_pow (dvd_trans (by exact_mod_cast h : p ∣ 1728) (by decide : 1728 ∣ 6^6))) (by
    intro p _
    obtain ⟨u,v,w,h,eq⟩ := finitePoint p
    norm_num at eq
    exact ⟨u,v,w,h,by push_cast; linear_combination eq⟩)
  have dvd : d ∣ 6 := Int.natAbs_dvd_natAbs.mp support
  convert zero_j_signed_divisor_test 6 1 (by decide) (by decide) d dvd
    (by norm_num; exact realPoint) (by norm_num; exact finitePoint 2) using 1; norm_num

end DyadicDescent
#print axioms DyadicDescent.zero_j_six_dual_global

import ZeroJSmoothForwardKernel

/-! The minus-two quartic fails over the two-adics for odd integral twist
parameters. This settles both rational Sha kernels for odd smooth twists. -/
namespace DyadicDescent
open scoped WithZero

theorem zero_j_odd_minus_two (c : ℤ) (odd : Odd c) :
    ¬ LocallySolubleQuartic ℚ_[2] (3*(c:ℚ)) (3*(c:ℚ)^2) (-2) := by
  rintro ⟨u,v,w,h,eq⟩
  let ν := Padic.mulValuation (p := 2)
  have val (n : ℤ) : ν (n:ℚ_[2]) = Int.padicValuation 2 n :=
    DFunLike.congr_fun Padic.comap_mulValuation_eq_int_padicValuation n
  have hi := (val (-6*c)).trans_le (Int.padicValuation_le_one _ _)
  have unit : ν ((-3*c^2:ℤ):ℚ_[2]) = 1 := (val _).trans
    (Int.padicValuation_eq_one_iff.mpr (by
      have o : Odd (-3*c^2) := (by decide : Odd (-3:ℤ)).mul (odd.pow)
      exact fun hh => (Int.not_even_iff_odd.mpr o) (even_iff_two_dvd.mpr hh)))
  obtain ⟨z,hz⟩ := square_valuation_of_quartic ν _ _ (-2) hi unit (by norm_num)
    ⟨u,v,w,h,by
      simp only [map_mul,map_intCast,map_ofNat,map_pow,map_neg,Int.cast_mul,Int.cast_neg,
        Int.cast_ofNat,Int.cast_pow] at eq ⊢
      linear_combination eq⟩
  have vx : ν (-2:ℚ_[2]) = WithZero.exp (-1:ℤ) := by
    rw [Valuation.map_neg,←Int.padicValuation_self 2]
    exact val 2
  rw [vx] at hz
  have nz : z ≠ 0 := by rintro rfl; simp at hz
  have e := congrArg WithZero.log hz
  rw [WithZero.log_exp,WithZero.log_mul nz nz] at e
  omega

theorem zero_j_odd_smooth_sha_two (c : ℤ) (odd : Odd c) (k : ℕ) (smooth : c ∣ 6^k)
    (S : (descentModel (3*(c:ℚ)) (3*(c:ℚ)^2)).tateShafarevich) (two : 2 • S = 0) : S = 0 :=
  zero_j_smooth_sha_two c (by rintro rfl; simp at odd) k smooth
    (fun localPoint => (zero_j_odd_minus_two c odd localPoint).elim) S two

end DyadicDescent
#print axioms DyadicDescent.zero_j_odd_smooth_sha_two

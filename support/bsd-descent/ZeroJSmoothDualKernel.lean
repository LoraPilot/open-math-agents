import ZeroJSixSha

/-! The second isogeny kernel over the rationals for integral zero-j twist
parameters supported on two and three. -/
namespace DyadicDescent

theorem zero_j_smooth_second_kernel (c : ℤ) (nc : c ≠ 0) (k : ℕ) (smooth : c ∣ 6^k)
    (hb : -3*(c:ℚ)^2 ≠ 0) (hd : (-6*(c:ℚ))^2-4*(-3*(c:ℚ)^2) ≠ 0)
    (S : (descentModel (-6*(c:ℚ)) (-3*(c:ℚ)^2)).tateShafarevich)
    (kill : descentShaHom _ _ hb hd S = 0) : S = 0 := by
  apply kernel_zero_of_squarefree_test _ _ hb hd _ S kill
  intro d nd sf realPoint finitePoint
  have supp := squarefree_quartic_support_six (12*c) (48*c^2) d nd sf (by
    intro p hp h
    have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases prime.dvd_mul.mp h with h | h
    · exact hp.dvd_of_dvd_pow (dvd_trans (by exact_mod_cast h : p ∣ 48) (by decide : 48 ∣ 6^4))
    · have h6 := prime.dvd_of_dvd_pow (dvd_trans (prime.dvd_of_dvd_pow h) smooth)
      exact_mod_cast h6) (by
    intro p _
    obtain ⟨u,v,w,h,eq⟩ := finitePoint p
    refine ⟨u,v,w,h,?_⟩
    simp only [map_mul,map_intCast,map_ofNat,map_pow,map_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at eq ⊢
    linear_combination eq)
  have dvd : d ∣ 6 := Int.natAbs_dvd_natAbs.mp supp
  simpa using (zero_j_signed_divisor_test (c:ℚ) 1 (by exact_mod_cast nc) one_ne_zero d dvd
    (by simpa using realPoint) (by simpa using finitePoint 2)).2

end DyadicDescent
#print axioms DyadicDescent.zero_j_smooth_second_kernel

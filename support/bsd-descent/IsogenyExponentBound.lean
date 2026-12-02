import GeneralIsogenySha

/-! Transfer of dyadic exponent bounds through the explicit descent isogeny. -/
namespace DyadicDescent

/-- An exponent bound on the two-primary Sha of the target costs at most one
power of two on the source, over the same number field. -/
theorem descent_sha_exponent_bound {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (e : ℕ)
    (bound : ∀ y : (descentModel (-2*a) (a^2-4*b)).tateShafarevich,
      (∃ k : ℕ, (2^k : ℕ) • y = 0) → (2^e : ℕ) • y = 0)
    (x : (descentModel a b).tateShafarevich) (hx : ∃ k : ℕ, (2^k : ℕ) • x = 0) :
    (2^(e+1) : ℕ) • x = 0 := by
  obtain ⟨k,hk⟩ := hx
  let f := descentShaHom a b hb hd
  let g := descentDualShaHom a b hb hd
  have h := bound (f x) ⟨k,by rw [← map_nsmul,hk,map_zero]⟩
  rw [pow_succ,mul_smul,← descent_dual_after_forward a b hb hd x]
  exact (map_nsmul g (2^e) (f x)).symm.trans (by rw [h,map_zero])

end DyadicDescent

#print axioms DyadicDescent.descent_sha_exponent_bound

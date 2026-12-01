import UniformShaIsogenyDepth

namespace DyadicDescent

/-- Each correction may use its own finite-order witness on the isogenous
curve. Together they exclude a finite depth for the specified dual image. -/
theorem sha_fiber_pairing_test {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    {C M : Type*} [AddCommGroup C] [AddCommGroup M]
    (W : (descentModel (-2*a) (a^2-4*b)).tateShafarevich)
    (pair : (descentModel (-2*a) (a^2-4*b)).tateShafarevich →+ C →+ M)
    (witness : ∀ d : (descentDualShaHom a b hb hd).ker, ∃ (n : ℕ) (y : C),
      (2^n : ℕ) • y = 0 ∧ pair (W+d.val) y ≠ 0) :
    ∃ n : ℕ, ∀ x, (2^(n+1) : ℕ) • x ≠ descentDualShaHom a b hb hd W := by
  classical
  by_contra! deep
  obtain ⟨d, levels⟩ := (uniform_sha_isogeny_depth a b hb hd W).mp deep
  obtain ⟨n,y,kill,hit⟩ := witness d
  obtain ⟨x,hx⟩ := levels n
  apply hit
  rw [hx,map_nsmul,AddMonoidHom.nsmul_apply,←map_nsmul,kill,map_zero]

end DyadicDescent
#print axioms DyadicDescent.sha_fiber_pairing_test

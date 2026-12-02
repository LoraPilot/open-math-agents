import KernelDepthCutoff

/-! Beyond the isogeny kernel cutoff the image calculation is exact at finite depth. -/
namespace DyadicDescent

theorem eventual_dual_kernel_image {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    ∃ N : ℕ, ∀ n ≥ N, ∀ y : g.ker,
      (∃ z, (2^n : ℕ) • z = y.val) ↔
      ∃ x : (descentModel a b).tateShafarevich, 2 • x = 0 ∧ f x = y.val ∧
        ∃ w, (2^n : ℕ) • w = x := by
  intro f g
  obtain ⟨N,cut⟩ := sha_kernel_depth_cutoff a b hb hd
  refine ⟨N,fun n hn y => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨z,hz⟩ := ((cut n hn).2 y).mp hit (n+1)
    let w := g z
    let x := (2^n : ℕ) • w
    have twice : 2 • ((2^n : ℕ) • z) = y.val := by rw [←mul_smul,←pow_succ',hz]
    have rep : x = g ((2^n : ℕ) • z) := (map_nsmul g _ _).symm
    refine ⟨x,?_,?_,w,rfl⟩
    · rw [rep,←map_nsmul,twice]; exact y.property
    · rw [rep]; exact (descent_forward_after_dual a b hb hd _).trans twice
  · rintro ⟨x,_,fx,w,hw⟩
    exact ⟨f w,(map_nsmul f _ _).symm.trans ((congrArg f hw).trans fx)⟩

end DyadicDescent
#print axioms DyadicDescent.eventual_dual_kernel_image

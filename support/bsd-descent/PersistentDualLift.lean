import GeneralIsogenySha

namespace DyadicDescent

/-- For any prescribed dual lift of the bottom class, the tower selects a single
dual-kernel correction that works at every depth. -/
theorem persistent_dual_lift_correction {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich)
    (half : ∀ n, 2 • S (n+1)=S n)
    (W : (descentModel (-2*a) (a^2-4*b)).tateShafarevich)
    (lift : descentDualShaHom a b hb hd W=S 0) :
    ∃ D : (descentDualShaHom a b hb hd).ker,
      ∀ n, W+D.val = (2^n : ℕ) • descentShaHom a b hb hd (S (n+1)) := by
  let f := descentShaHom a b hb hd
  have eq : descentDualShaHom a b hb hd (f (S 1))=S 0 :=
    (descent_dual_after_forward a b hb hd (S 1)).trans (half 0)
  refine ⟨⟨f (S 1)-W,by change descentDualShaHom a b hb hd _=0; rw [map_sub,eq,lift,sub_self]⟩,?_⟩
  intro n
  change W+(f (S 1)-W) = (2^n : ℕ) • f (S (n+1))
  have shift : S 1 = (2^n : ℕ) • S (n+1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,half,←ih]
  calc
    W+(f (S 1)-W) = f (S 1) := by abel
    _ = (2^n : ℕ) • f (S (n+1)) := by simpa only [map_nsmul] using congrArg f shift

end DyadicDescent
#print axioms DyadicDescent.persistent_dual_lift_correction

import GeneralIsogenySha

/-! Exactness at the dual kernel on the part admitting compatible halves. -/
namespace DyadicDescent

/-- A dual-kernel class with a tower of halves comes from a two-torsion class
with its own tower. The preimage is the dual image of the first half. -/
theorem coherent_dual_kernel_iff {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (y : (descentModel (-2*a) (a^2-4*b)).tateShafarevich) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    (g y = 0 ∧ ∃ t : ℕ → _, t 0 = y ∧ ∀ n, 2 • t (n+1) = t n) ↔
      ∃ x : (descentModel a b).tateShafarevich, 2 • x = 0 ∧ f x = y ∧
        ∃ s : ℕ → _, s 0 = x ∧ ∀ n, 2 • s (n+1) = s n := by
  intro f g
  constructor
  · rintro ⟨ker,t,start,half⟩
    refine ⟨g (t 1),?_,?_,fun n => g (t (n+1)),rfl,?_⟩
    · rw [←map_nsmul,half 0,start,ker]
    · exact (descent_forward_after_dual a b hb hd _).trans ((half 0).trans start)
    · intro n; rw [←map_nsmul,half]
  · rintro ⟨x,two,rfl,s,start,half⟩
    refine ⟨(descent_dual_after_forward a b hb hd _).trans two,fun n => f (s n),
      congrArg f start,fun n => ?_⟩
    rw [←map_nsmul,half]

end DyadicDescent
#print axioms DyadicDescent.coherent_dual_kernel_iff

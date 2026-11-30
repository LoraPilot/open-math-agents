import IsogenyFiberDepth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.ByContra

namespace DyadicDescent

/-- For a finite dual kernel a single correction witnesses arbitrarily deep
divisibility, even if the original finite-depth preimages were chosen independently. -/
theorem uniform_isogeny_fiber_depth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) [Finite g.ker] (double : ∀ x, g (f x)=2 • x)
    (w : B) :
    (∀ n : ℕ, ∃ x : A, (2^(n+1) : ℕ) • x=g w) ↔
      ∃ d : g.ker, ∀ n : ℕ, ∃ x : A, w+d.val=(2^n : ℕ) • f x := by
  classical
  refine ⟨?_,?_⟩
  · intro deep
    by_contra! bad
    choose level fails using bad
    obtain ⟨N,bound⟩ := (Set.finite_range level).bddAbove
    obtain ⟨d,x,hit⟩ := (isogeny_fiber_depth_iff f g double w N).mp (deep N)
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (bound (Set.mem_range_self d))
    apply fails d ((2^m : ℕ) • x)
    rw [map_nsmul,←mul_smul,←pow_add,←hm]
    exact hit
  · rintro ⟨d,all⟩ n
    exact (isogeny_fiber_depth_iff f g double w n).mpr ⟨d,all n⟩

end DyadicDescent
#print axioms DyadicDescent.uniform_isogeny_fiber_depth

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.GroupAction.Basic

namespace OrbitDescent

theorem orbit_coboundary {G A S : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] [MulAction G S] [Fintype S]
    (z : G → A) (u : S → A)
    (hu : ∀ g s, u (g • s) = z g + g • u s) :
    ∃ b : A, ∀ g, Fintype.card S • z g = g • b - b := by
  classical
  refine ⟨-(∑ s, u s), ?_⟩
  intro g
  have e : ∑ s, u (g • s) = ∑ s, u s :=
    Equiv.sum_comp (MulAction.toPerm g) u
  simp only [hu, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum] at e
  rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq e

end OrbitDescent
#print axioms OrbitDescent.orbit_coboundary

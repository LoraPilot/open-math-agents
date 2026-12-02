import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Tactic

namespace DyadicDescent
open scoped BigOperators

/-- Transfer a crossed homomorphism by summing its translates over left cosets. -/
theorem coset_transfer_cocycle {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [Fintype (G ⧸ H)] (c : H → A)
    (cross : ∀ h k, c (h*k) = c h + h.val • c k) :
    ∃ C : G → A, (∀ g h, C (g*h) = C g + g • C h) ∧
      ∀ g, C g = ∑ q : G ⧸ H, (g • q).out •
        c ⟨(g • q).out⁻¹ * (g*q.out), by
          apply QuotientGroup.leftRel_apply.mp
          apply Quotient.exact
          exact (Quotient.out_eq (g • q)).trans
            (congrArg (fun r : G ⧸ H => g • r) (Quotient.out_eq q)).symm⟩ := by
  classical
  let k (g : G) (q : G ⧸ H) : H := ⟨(g • q).out⁻¹ * (g*q.out), by
    apply QuotientGroup.leftRel_apply.mp
    apply Quotient.exact
    exact (Quotient.out_eq (g • q)).trans
      (congrArg (fun r : G ⧸ H => g • r) (Quotient.out_eq q)).symm⟩
  let t (g : G) (q : G ⧸ H) := (g • q).out • c (k g q)
  refine ⟨fun g => ∑ q, t g q,fun g h => ?_,fun _ => rfl⟩
  have term (q : G ⧸ H) : t (g*h) q = t g (h • q) + g • t h q := by
    have mul : k (g*h) q = k g (h • q) * k h q := by
      apply Subtype.ext
      simp [k,mul_smul,mul_assoc]
    simp only [t,mul,mul_smul,cross,smul_add]
    congr 1
    simp [k,←mul_smul]
  simp only [term,Finset.sum_add_distrib,← Finset.smul_sum]
  exact congrArg (· + g • ∑ q, t h q) (Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm (G ⧸ H)) _)

end DyadicDescent
#print axioms DyadicDescent.coset_transfer_cocycle

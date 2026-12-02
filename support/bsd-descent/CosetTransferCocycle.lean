import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic

namespace DyadicDescent
open scoped BigOperators

noncomputable def transferFactor {G : Type*} [Group G] (H : Subgroup G) (g : G) (q : G ⧸ H) : H := ⟨(g • q).out⁻¹ * (g*q.out), by
    apply QuotientGroup.leftRel_apply.mp
    apply Quotient.exact
    exact (Quotient.out_eq (g • q)).trans
      (congrArg (fun r : G ⧸ H => g • r) (Quotient.out_eq q)).symm⟩

noncomputable def cosetTransfer {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [Fintype (G ⧸ H)] (c : H → A) (g : G) : A :=
  ∑ q : G ⧸ H, (g • q).out • c (transferFactor H g q)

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
  let k := transferFactor H
  let t (g : G) (q : G ⧸ H) := (g • q).out • c (k g q)
  refine ⟨fun g => ∑ q, t g q,fun g h => ?_,fun _ => rfl⟩
  have term (q : G ⧸ H) : t (g*h) q = t g (h • q) + g • t h q := by
    have mul : k (g*h) q = k g (h • q) * k h q := by
      apply Subtype.ext
      simp [k,transferFactor,mul_smul,mul_assoc]
    simp only [t,mul,mul_smul,cross,smul_add]
    congr 1
    simp [k,transferFactor,←mul_smul]
  simp only [term,Finset.sum_add_distrib,← Finset.smul_sum]
  exact congrArg (· + g • ∑ q, t h q) (Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm (G ⧸ H)) _)

/-- The witness for the transferred coboundary is the sum of the translates of P. -/
theorem coset_transfer_change {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    (H : Subgroup G) [Fintype (G ⧸ H)] (c b : H → A) (P : A)
    (diff : ∀ h : H, b h - c h = h.val • P - P) (g : G) :
    let Q := ∑ q : G ⧸ H, q.out • P
    cosetTransfer H b g - cosetTransfer H c g = g • Q - Q := by
  intro Q
  unfold cosetTransfer
  rw [← Finset.sum_sub_distrib]
  have sub (q : G ⧸ H) := congrArg (fun z : A => (g • q).out • z) (diff (transferFactor H g q))
  simp only [smul_sub] at sub
  simp only [sub]
  have term (q : G ⧸ H) :
      (g • q).out • ((transferFactor H g q).val • P) = g • (q.out • P) := by
    simp [transferFactor,← mul_smul]
  simp only [term,Finset.sum_sub_distrib,← Finset.smul_sum]
  exact congrArg (g • Q - ·) (Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H))
    (fun q => q.out • P))

/-- Transfer along an open subgroup of finite index preserves continuity. -/
theorem continuous_cosetTransfer {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup A] [TopologicalSpace A] [ContinuousAdd A]
    [DistribMulAction G A] [ContinuousSMul G A] (H : Subgroup G) [Fintype (G ⧸ H)]
    (ho : IsOpen (H : Set G)) {c : H → A} (hc : Continuous c) :
    Continuous (cosetTransfer H c) := by
  let : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology ho
  have section_cont : Continuous (fun q : G ⧸ H => q.out) := continuous_of_discreteTopology
  apply continuous_finsetSum
  intro q _
  have rep : Continuous (fun g : G => (g • q).out) := section_cont.comp (continuous_id.smul (continuous_const (y := q)))
  have factor : Continuous (fun g : G => transferFactor H g q) :=
    (rep.inv.mul (continuous_id.mul continuous_const)).subtype_mk _
  exact rep.smul (hc.comp factor)

end DyadicDescent
#print axioms DyadicDescent.coset_transfer_cocycle
#print axioms DyadicDescent.coset_transfer_change
#print axioms DyadicDescent.continuous_cosetTransfer

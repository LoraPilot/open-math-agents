import GeneralRestrictionQuartic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace DyadicDescent
open CategoryTheory WeierstrassCurve.Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical Valued

def LocallySolubleQuartic {K : Type} [Field K] (V : Type) [Field V] [Algebra K V]
    (a b r : K) : Prop :=
  ∃ u v w : V, (u ≠ 0 ∨ v ≠ 0) ∧ algebraMap K V r*w^2=(algebraMap K V r)^2*u^4-
    2*algebraMap K V a*algebraMap K V r*u^2*v^2+((algebraMap K V a)^2-4*algebraMap K V b)*v^4

set_option maxHeartbeats 1500000 in
theorem quadratic_mem_sha_iff {K : Type} [Field K] [NumberField K]
    (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hr : r ≠ 0)
    (t : AlgebraicClosure K) (nt : t ≠ 0) (tr : t^2=algebraMap K _ r)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) :
    π _ 1 z ∈ (descentModel a b).tateShafarevich ↔
      (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b r) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) a b r) := by
  let infChar (v : InfinitePlace K) : CharZero v.Completion := Algebra.charZero_of_charZero K _
  let finChar (v : HeightOneSpectrum (𝓞 K)) : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  constructor
  · intro S
    constructor
    all_goals
      intro v
      apply quartic_of_restriction a b r hb hd hr t tr z hT hz
    · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.1 v
    · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.2 v
  · rintro ⟨inf,fin⟩
    constructor
    all_goals
      apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
      intro v
    · obtain ⟨u,v',w,n,H⟩ := inf v
      let _ : NontriviallyNormedField v.Completion := {
        (inferInstance : NormedField v.Completion) with
        non_trivial := by
          refine ⟨((WithAbs.equiv v.1).symm (2 : K) : v.Completion),?_⟩
          rw [InfinitePlace.Completion.norm_coe, RingEquiv.apply_symm_apply]
          have h := v.map_natCast 2
          norm_num at h ⊢
          linarith }
      have dense : DenseRange (algebraMap K v.Completion) := by
        apply (InfinitePlace.Completion.denseRange_coe v).mono
        rintro _ ⟨y,rfl⟩
        exact ⟨WithAbs.equiv v.1 y,rfl⟩
      exact restriction_zero_of_local_quartic (K := K) (V := v.Completion) dense
        a b r hb hd hr t nt tr z hT hz u v' w n H
    · obtain ⟨u,v',w,n,H⟩ := fin v
      exact restriction_zero_of_local_quartic (K := K) (V := v.adicCompletion K) (v.denseRange_algebraMap K)
        a b r hb hd hr t nt tr z hT hz u v' w n H

end DyadicDescent
#print axioms DyadicDescent.quadratic_mem_sha_iff

import CompletedIntegerApproximation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Reduction from the completed valuation ring to global residues at every prime power. -/
namespace DyadicDescent
open IsDedekindDomain WithZero

theorem completed_integer_residue {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) (n : ℕ) :
    ∃ q : v.adicCompletionIntegers K →+* R ⧸ v.asIdeal^n,
      ∀ a : R, q (algebraMap R _ a) = Ideal.Quotient.mk _ a := by
  let F := v.adicCompletion K
  let A := v.adicCompletionIntegers K
  let b := exp (-(n : ℤ))
  let I : Ideal A :=
    { carrier := {x | Valued.v (x:F) ≤ b}
      zero_mem' := by change Valued.v (0:F) ≤ b; simp
      add_mem' := fun {x y} hx hy => (Valued.v.map_add (x:F) y).trans (max_le hx hy)
      smul_mem' := fun r x hx => by
        change Valued.v ((r:F)*(x:F)) ≤ b
        rw [map_mul]
        exact (mul_le_of_le_one_left' r.property).trans hx }
  let h := (Ideal.Quotient.mk I).comp (algebraMap R A)
  have ker : RingHom.ker h = v.asIdeal^n := by
    ext a
    change Ideal.Quotient.mk I (algebraMap R A a) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Valued.v (algebraMap R F a) ≤ b ↔ _
    rw [v.valuedAdicCompletion_eq_valuation,v.valuation_of_algebraMap]
    exact v.intValuation_le_pow_iff_mem a n
  have sur : Function.Surjective h := by
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    let γ := Units.mk0 b exp_ne_zero
    have small : (γ : WithZero (Multiplicative ℤ)) ≤ 1 := by
      change exp (-(n:ℤ)) ≤ 1
      rw [← exp_zero,exp_le_exp]; omega
    obtain ⟨a,ha⟩ := completed_integer_approximation v x γ small
    refine ⟨a,Ideal.Quotient.eq.mpr ?_⟩
    exact ha.le
  let e := RingHom.quotientKerEquivOfSurjective sur
  let k := Ideal.quotEquivOfEq ker
  refine ⟨k.toRingHom.comp (e.symm.toRingHom.comp (Ideal.Quotient.mk I)),?_⟩
  intro a
  change k (e.symm (h a)) = _
  have he : e (Ideal.Quotient.mk _ a) = h a := rfl
  rw [← he,e.symm_apply_apply]
  rfl

/-- Completion preserves the residue field, including its cardinality. -/
theorem completed_residue_equiv {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    Nonempty (IsLocalRing.ResidueField (v.adicCompletionIntegers K) ≃+* R ⧸ v.asIdeal) := by
  classical
  obtain ⟨p,hp⟩ := completed_integer_residue (K := K) v 1
  let t := Ideal.quotEquivOfEq (pow_one v.asIdeal)
  let q := t.toRingHom.comp p
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨algebraMap R _ a,?_⟩
    change t (p _) = _
    rw [hp]
    rfl
  let _ := Ideal.Quotient.field v.asIdeal
  let e := Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal q onto).symm
  exact ⟨e.trans (RingHom.quotientKerEquivOfSurjective onto)⟩

end DyadicDescent
#print axioms DyadicDescent.completed_residue_equiv
#print axioms DyadicDescent.completed_integer_residue

import FiniteValuationCenter
import Mathlib.Topology.Algebra.Valued.NormedValued

namespace DyadicDescent
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NNReal

/-- An embedding into a complete ultrametric field factors through a finite
completion whenever the induced absolute value on the number field is nontrivial. -/
theorem finite_normed_completion_embedding {L W : Type*} [Field L] [NumberField L]
    [NormedField W] [IsUltrametricDist W] [CompleteSpace W] (j : L →+* W)
    (small : ∃ a : L, a ≠ 0 ∧ ‖j a‖ < 1) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (f : w.adicCompletion L →+* W),
      Continuous f ∧ ∀ x : L, f (algebraMap L _ x) = j x := by
  let : NormedField L := NormedField.induced L W j j.injective
  let : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    change ‖j (x + y)‖ ≤ max ‖j x‖ ‖j y‖
    simpa using IsUltrametricDist.norm_add_le_max (j x) (j y)
  let : Valued L ℝ≥0 := NormedField.toValued
  obtain ⟨w, hw⟩ := finite_place_of_nontrivial_valuation (NormedField.valuation (K := L))
    ((Valuation.isNontrivial_iff_exists_lt_one _).mpr small)
  let g := j.comp (WithVal.equiv (w.valuation L)).toRingHom
  have hj : Isometry j := Isometry.of_dist_eq fun _ _ => rfl
  have hg : Continuous g := hj.continuous.comp (hw.uniformContinuous_equiv rfl).continuous
  let f := UniformSpace.Completion.extensionHom g hg
  refine ⟨w, f.comp (adicCompletion.equiv L w).toRingHom, ?_, ?_⟩
  · exact UniformSpace.Completion.continuous_extension.comp (adicCompletion.continuous_toCompletion L w)
  · intro x
    exact UniformSpace.Completion.extensionHom_coe g hg ((WithVal.equiv _).symm x)

end DyadicDescent
#print axioms DyadicDescent.finite_normed_completion_embedding

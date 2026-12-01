import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace DyadicDescent
open NumberField IsDedekindDomain HeightOneSpectrum

/-- Embed the rational completion below a finite place into the
corresponding number-field completion. -/
theorem finite_completion_below (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let v := w.under (𝓞 ℚ)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := uniformContinuous_algebraMap_liesOver ℚ K v w
  let f := UniformSpace.Completion.mapRingHom _ hc.continuous
  exact ⟨v, ⟨((adicCompletion.equiv K w).symm.toRingHom.comp f).comp
    (adicCompletion.equiv ℚ v).toRingHom⟩⟩

end DyadicDescent
#print axioms DyadicDescent.finite_completion_below

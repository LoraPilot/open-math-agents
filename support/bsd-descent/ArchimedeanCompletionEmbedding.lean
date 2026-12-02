import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

namespace DyadicDescent
open NumberField

/-- Complete a specified complex embedding with its original choice of conjugate. -/
theorem archimedean_completion_embedding {L : Type*} [Field L] (e : L →+* ℂ) :
    ∃ f : (InfinitePlace.mk e).Completion →+* ℂ,
      Isometry f ∧ ∀ x : L, f (algebraMap L _ x) = e x := by
  let w := InfinitePlace.mk e
  let g := e.comp (WithAbs.equiv w.1).toRingHom
  have hg : Isometry g := AddMonoidHomClass.isometry_of_norm g fun _ => rfl
  refine ⟨hg.extensionHom.comp (InfinitePlace.Completion.equiv w).toRingHom,
    hg.completion_extension.comp (InfinitePlace.Completion.isometry_toCompletion w), ?_⟩
  intro x
  exact hg.extensionHom_coe ((WithAbs.equiv w.1).symm x)

end DyadicDescent

#print axioms DyadicDescent.archimedean_completion_embedding

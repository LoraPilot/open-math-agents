import Mathlib.FieldTheory.Normal.Basic

namespace DyadicDescent

/-- Compare the global embeddings selected by the two paths through a
completion tower. The same automorphism intertwines both restriction maps. -/
theorem conjugacy_of_compatible_embeddings {K A B H : Type*}
    [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B] [Normal K A] [Group H]
    (i j : A →ₐ[K] B) (s t : H →* (A ≃ₐ[K] A)) (u : H →* (B ≃ₐ[K] B))
    (hs : ∀ h x, i (s h x) = u h (i x))
    (ht : ∀ h x, j (t h x) = u h (j x)) :
    ∃ g : A ≃ₐ[K] A, (∀ x, j (g x) = i x) ∧ ∀ h, t h * g = g * s h := by
  letI : Algebra A B := j.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let g := i.restrictNormal' A
  have hg (x : A) : j (g x) = i x := i.restrictNormal_commutes A x
  refine ⟨g,hg,fun h => ?_⟩
  ext x
  apply j.injective
  change j (t h (g x)) = j (g (s h x))
  rw [ht,hg,hg,hs]

end DyadicDescent
#print axioms DyadicDescent.conjugacy_of_compatible_embeddings

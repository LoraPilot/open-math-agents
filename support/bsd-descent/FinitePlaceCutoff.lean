import SingleLocalDecomposition

/-! One torsion field splits any locally soluble cocycle on a prescribed finite family of places. -/

namespace DyadicDescent
open WeierstrassCurve NumberField IsDedekindDomain
open OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

theorem finite_place_cutoff (E : Affine ℚ) [E.IsElliptic] {ι : Type} [Fintype ι]
    (v : ι → HeightOneSpectrum (𝓞 ℚ))
    (U : ∀ t : ι, AddSubgroup (E.baseChange ((v t).adicCompletion ℚ)).Point)
    [∀ t, (U t).FiniteIndex] (half : ∀ t (P : U t), ∃ Q : U t, (2 : ℕ) • Q=P) :
    ∃ b : ℕ, ∀ n (d : locallyTrivialCocycles E), (∀ g, (2^n : ℕ) • d.val g=0) →
      ∀ t : ι, let V := (v t).adicCompletion ℚ
      ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
        (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
        (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
        (∀ x, τ (j x)=j (σ x)) →
        (∀ P : E.galoisRepresentation, (2^(n+b) : ℕ) • P=0 → E.galoisRepresentation.ρ σ P=P) →
        d.val σ=0 := by
  classical
  let depth (t : ι) := (U t).index.factorization 2
  refine ⟨Finset.univ.sup depth,?_⟩
  intro n d tors t V j τ σ compat fixed
  apply single_local_decomposition_cutoff E V (U t) (half t) j d (d.property.2.2.2 (v t)) n tors τ σ compat
  intro P hP
  apply fixed P
  have bound : depth t ≤ Finset.univ.sup depth := Finset.le_sup (Finset.mem_univ t)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le bound
  rw [hk,← Nat.add_assoc,pow_add,mul_comm,mul_smul,hP,smul_zero]

end DyadicDescent
#print axioms DyadicDescent.finite_place_cutoff

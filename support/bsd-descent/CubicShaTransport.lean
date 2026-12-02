import CubicCohomologyTransport
import CubicTowerGrowth
import BaseChangeShaHom

/-! Cubic transport preserves Sha and gives the trace decomposition on its towers. -/
namespace DyadicDescent
open WeierstrassCurve CategoryTheory TopRep ContinuousCohomology

theorem cubic_sha_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let D := E.baseChange K
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
        ∀ x, T (T (T x)) = x := by
  intro D φ
  obtain ⟨f,third⟩ := cubic_cohomology_transport E σ period
  let R := (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom
  have mem (x : D.tateShafarevich) : R x.val ∈ D.tateShafarevich := by
    let : Algebra K K := σ.toRingHom.toAlgebra
    exact restriction_mem_sha D D f x
  let T := (R.comp D.tateShafarevich.subtype).codRestrict _ mem
  exact ⟨f,T,fun _ => rfl,fun x => Subtype.ext (third x.val)⟩

/-- A cubic tower forces either a fixed tower or quadratic growth in dyadic Sha torsion. -/
theorem cubic_sha_tower_growth (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let D := E.baseChange K
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, 2 • S (n+1) = S n) →
        (∃ U : ℕ → D.tateShafarevich, U 0 ≠ 0 ∧ 2 • U 0 = 0 ∧
          (∀ n, 2 • U (n+1) = U n) ∧ ∀ n, T (U n) = U n) ∨
        (∀ i : ℕ, let d := 2^(i+1)
          Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich // d • x = 0})) := by
  intro D φ
  obtain ⟨f,T,compat,third⟩ := cubic_sha_transport E σ period
  refine ⟨f,T,compat,fun S nz two halves => ?_⟩
  obtain ⟨U,nu,bu,hu,fixed | trace⟩ := cubic_trace_tower T third S nz two halves
  · exact Or.inl ⟨U,nu,bu,hu,fixed⟩
  · exact Or.inr (cubic_tower_level_embedding T third U nu bu hu (trace 0))

end DyadicDescent
#print axioms DyadicDescent.cubic_sha_transport
#print axioms DyadicDescent.cubic_sha_tower_growth

import CubicCohomologyTransport
import CubicTraceTower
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

end DyadicDescent
#print axioms DyadicDescent.cubic_sha_transport

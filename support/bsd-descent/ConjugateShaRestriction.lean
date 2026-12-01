import OddShaDetection

/-! Transport a rational curve's Sha classes along number-field isomorphisms. -/
namespace DyadicDescent
open WeierstrassCurve

/-- After identifying the conjugate curve with its rational model, restriction
along a field isomorphism gives an injective additive map on Sha. -/
theorem conjugate_sha_embedding (E : Affine ℚ) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] (σ : K ≃ₐ[ℚ] L) :
    ∃ f : (E.baseChange K).tateShafarevich →+ (E.baseChange L).tateShafarevich,
      Function.Injective f := by
  let : Algebra K L := σ.toRingHom.toAlgebra
  have degree : Module.finrank K L = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr σ.bijective
  let : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  let r := numberFieldShaRestriction (E.baseChange K) L
  have inj : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).2
    intro x h
    simpa [degree] using degree_kills_sha_restriction_kernel (E.baseChange K) L x h
  have eq : (E.baseChange K).baseChange L = E.baseChange L := by
    change (E.map (algebraMap ℚ K)).map σ.toRingHom = E.map (algebraMap ℚ L)
    ext <;> exact σ.commutes _
  exact eq ▸ (show ∃ f : (E.baseChange K).tateShafarevich →+
    ((E.baseChange K).baseChange L).tateShafarevich, Function.Injective f from ⟨r,inj⟩)

end DyadicDescent
#print axioms DyadicDescent.conjugate_sha_embedding

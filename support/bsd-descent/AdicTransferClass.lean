import AdicCosetShaWitness
import RegisteredTransferClass

namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain
open DescentPrincipal
private noncomputable abbrev fixing {F : Type} [Field F] (L : IntermediateField F (AlgebraicClosure F)) :
    Subgroup (Field.absoluteGaloisGroup F) := L.fixingSubgroup


/-- Summing the transported upstairs cocycle kills the registered transfer
class at every finite place, for any intertwining coefficient map. -/
theorem adic_transfer_class {F : Type} [Field F] [NumberField F]
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich)
    (X : TopRep.{0} ℤ (Field.absoluteGaloisGroup F))
    [DistribMulAction (Field.absoluteGaloisGroup F) X]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : X), g • P = X.ρ g P)
    [Fintype (Field.absoluteGaloisGroup F ⧸ fixing L)]
    (b : E.galoisRepresentation →+ X)
    (transport : ∀ (h : L.fixingSubgroup) P,
      b (E.galoisRepresentation.ρ ((L.fixingSubgroupEquiv.trans e.autCongr) h) P) = X.ρ h.val (b P)) :
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let c (h : L.fixingSubgroup) := b (inhom _ z (u h))
    ∀ y : cocycles X 1, (∀ g, inhom X y g = cosetTransfer (fixing L) c g) →
      π X 1 y ∈ ContinuousCohomology.tateShafarevich
        (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) X 1 := by
  intro u c y rep
  apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
  intro v
  apply transfer_local_restriction_zero X act (fixing L) c _ _ _ y rep
  · intro h k
    change b (inhom _ z (u (h*k))) = _
    exact (congrArg (fun t => b (inhom _ z t)) (u.map_mul h k)).trans
      ((congrArg b (inhom_mul z (u h) (u k))).trans
        ((b.map_add _ _).trans (congrArg (c h + ·)
          ((transport h _).trans (act h.val _).symm))))
  · intro q
    obtain ⟨P,hP⟩ := adic_coset_sha_witness v L q e E z hz
    refine ⟨b P,fun h fix => ?_⟩
    change b (inhom _ z _) = _
    exact (congrArg b (hP h fix)).trans ((b.map_sub _ _).trans
      (congrArg (· - b P) ((transport _ P).trans (act _ _).symm)))

end DyadicDescent
#print axioms DyadicDescent.adic_transfer_class

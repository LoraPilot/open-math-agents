import FiniteStabilizerShaWitness
import LocalCosetFactor

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve

/-- At the given local compositum a single upstairs point witnesses every
transfer factor for the chosen coset. -/
theorem finite_coset_sha_witness {F V K : Type} [Field F] [Field V] [CharZero V]
    (f : F →+* V) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    (q : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup)
    (j : AlgebraicClosure F →+* AlgebraicClosure V)
    (comm : ∀ (h : Field.absoluteGaloisGroup V) x,
      j ((Field.absoluteGaloisGroup.map f h).toAlgHom x) = h.toAlgHom (j x))
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (m : K ≃+* IntermediateField.adjoin V (Set.range (fun x : L => j (q.out x))))
    (a : L →+* K) (base : ∀ x : L, j (q.out x) = (m (a x) : AlgebraicClosure V))
    (small : ∃ x : L, x ≠ 0 ∧ ‖a x‖ < 1)
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich) :
    let W := IntermediateField.adjoin V (Set.range (fun x : L => j (q.out x)))
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∃ P : E.galoisRepresentation, ∀ h : W.fixingSubgroup,
      let t := u (transferFactor L.fixingSubgroup (Field.absoluteGaloisGroup.map f h.val) q)
      DescentPrincipal.inhom _ z t = E.galoisRepresentation.ρ t P - P := by
  intro W u
  obtain ⟨s,hs⟩ := local_coset_factor f L q j comm
  let i := (j.comp q.out.toRingHom).comp e.symm.toRingHom
  have bi (x : L) : i (algebraMap L _ x) = (m (a x) : AlgebraicClosure V) := by
    change j (q.out (e.symm (algebraMap L _ x))) = _
    rw [e.symm.commutes]
    exact base x
  obtain ⟨P,hP⟩ := finite_stabilizer_sha_witness W m a small i bi
    (u.toMonoidHom.comp s) (fun h x => by
      change j (q.out (e.symm (e ((s h).val (e.symm x))))) = _
      rw [e.symm_apply_apply]
      exact (hs h).2 (e.symm x)) E z hz
  refine ⟨P,fun h => ?_⟩
  rw [← (hs h).1]
  exact hP h

end DyadicDescent
#print axioms DyadicDescent.finite_coset_sha_witness

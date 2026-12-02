import FiniteNormedCompletion
import RelativeCompletionPlaces

namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain

/-- Transport the finite-place Sha witness along the specified embedding,
accounting for the choices of embeddings of algebraic closures. -/
theorem finite_normed_sha_witness {L W : Type} [Field L] [NumberField L]
    [NormedField W] [IsUltrametricDist W] [CompleteSpace W] [CharZero W]
    (j : L →+* W) (small : ∃ a : L, a ≠ 0 ∧ ‖j a‖ < 1)
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich) :
    ∃ P : E.galoisRepresentation, ∀ h : Field.absoluteGaloisGroup W,
      let s := Field.absoluteGaloisGroup.map j h
      DescentPrincipal.inhom _ z s = E.galoisRepresentation.ρ s P - P := by
  obtain ⟨w,f,_,hf⟩ := finite_normed_completion_embedding j small
  let V := w.adicCompletion L
  let : CharZero V := Algebra.charZero_of_charZero L _
  let q := algebraMap L V
  have zero := (ContinuousCohomology.mem_tateShafarevich
    (fun v : HeightOneSpectrum (𝓞 L) => v.adicCompletion L) E.galoisRepresentation 1
    (π _ 1 z)).mp hz.2 w
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero _ z zero
  let : Algebra L W := j.toAlgebra
  let : Normal L (AlgebraicClosure L) := (show IsGalois L (AlgebraicClosure L) from IsGalois.mk).2
  obtain ⟨a,ea,ha⟩ := IsogenyFiber.restriction_embedding q
  obtain ⟨b,eb,hb⟩ := IsogenyFiber.restriction_embedding f
  obtain ⟨c,ec,hc⟩ := IsogenyFiber.restriction_embedding j
  let i : AlgebraicClosure L →ₐ[L] AlgebraicClosure W :=
    { b.comp a with
      commutes' := fun x => (congrArg b (ea x)).trans ((eb _).trans (congrArg (algebraMap W _) (hf x))) }
  let k : AlgebraicClosure L →ₐ[L] AlgebraicClosure W := { c with commutes' := ec }
  let u : Field.absoluteGaloisGroup W →* (AlgebraicClosure W ≃ₐ[L] AlgebraicClosure W) :=
    { toFun := fun h => h.restrictScalars L, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let s := (Field.absoluteGaloisGroup.map q).toMonoidHom.comp
    (Field.absoluteGaloisGroup.map f).toMonoidHom
  obtain ⟨g,_,comm⟩ := conjugacy_of_compatible_embeddings i k s
    (Field.absoluteGaloisGroup.map j).toMonoidHom u
    (fun h x => (congrArg b (ha _ x)).trans (hb h (a x))) hc
  exact ⟨E.galoisRepresentation.ρ g Q - DescentPrincipal.inhom _ z g,
    DescentPrincipal.principal_on_conjugate z _ _ g comm Q
      (fun h => hQ (Field.absoluteGaloisGroup.map f h))⟩

end DyadicDescent
#print axioms DyadicDescent.finite_normed_sha_witness

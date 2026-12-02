import FiniteCosetShaWitness
import LocalCompositumDegree
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve

/-- The spectral norm supplies the complete model for each finite local compositum. -/
theorem spectral_coset_sha_witness {F V : Type} [Field F] [CharZero F] [NontriviallyNormedField V]
    [IsUltrametricDist V] [CompleteSpace V] [CharZero V]
    (f : F →+* V) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (q : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup)
    (j : AlgebraicClosure F →+* AlgebraicClosure V)
    (hj : ∀ x : F, j (algebraMap F _ x) = algebraMap V _ (f x))
    (comm : ∀ (h : Field.absoluteGaloisGroup V) x,
      j ((Field.absoluteGaloisGroup.map f h).toAlgHom x) = h.toAlgHom (j x))
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (small : ∃ x : F, x ≠ 0 ∧ ‖f x‖ < 1)
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich) :
    let W := IntermediateField.adjoin V (Set.range (fun x : L => j (q.out x)))
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∃ P : E.galoisRepresentation, ∀ h : W.fixingSubgroup,
      let t := u (transferFactor L.fixingSubgroup (Field.absoluteGaloisGroup.map f h.val) q)
      DescentPrincipal.inhom _ z t = E.galoisRepresentation.ρ t P - P := by
  intro W u
  let : Algebra F V := f.toAlgebra
  let b := (j.comp q.out.toRingHom).comp L.val.toRingHom
  let B : L →ₐ[F] AlgebraicClosure V :=
    { b with
      commutes' := fun x => by
        change j (q.out (algebraMap F _ x)) = _
        rw [q.out.commutes]
        exact hj x }
  obtain ⟨x,hx⟩ := Field.exists_primitive_element F L
  have dim : FiniteDimensional V W := by
    change FiniteDimensional V (IntermediateField.adjoin V (Set.range B))
    rw [(local_compositum_degree B x hx).1]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := V) _)
  let : NormedField W := spectralNorm.normedField V W
  let : CompleteSpace W := spectralNorm.completeSpace (K := V) (L := W)
  let : IsUltrametricDist W := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := V) (L := W))
  let a := B.toRingHom.codRestrict W.toSubfield.toSubring
    (fun y => IntermediateField.subset_adjoin V _ ⟨y,rfl⟩)
  obtain ⟨r,hr,hn⟩ := small
  have eq : a (algebraMap F L r) = algebraMap V W (f r) := Subtype.ext (B.commutes r)
  have hs : ∃ y : L, y ≠ 0 ∧ ‖a y‖ < 1 := by
    refine ⟨algebraMap F L r, (map_ne_zero_iff _ (algebraMap F L).injective).mpr hr, ?_⟩
    rw [eq]
    exact (spectralNorm_extends (K := V) (L := W) (f r)).trans_lt hn
  exact finite_coset_sha_witness f L q j comm e (RingEquiv.refl W) a (fun _ => rfl) hs E z hz

end DyadicDescent
#print axioms DyadicDescent.spectral_coset_sha_witness

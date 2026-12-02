import SpectralCosetShaWitness

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain

/-- At each registered finite place the fixed coset factors have one common
principal witness on the upstairs curve. -/
theorem adic_coset_sha_witness {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [FiniteDimensional F L]
    (q : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) ⧸ L.fixingSubgroup)
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich) :
    let V := v.adicCompletion F
    let r (h : Field.absoluteGaloisGroup V) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
      Field.absoluteGaloisGroup.map (algebraMap F V) h
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∃ P : E.galoisRepresentation, ∀ h : Field.absoluteGaloisGroup V, r h • q = q →
      let t := u (transferFactor L.fixingSubgroup (r h) q)
      DescentPrincipal.inhom _ z t = E.galoisRepresentation.ρ t P - P := by
  intro V r u
  let : NontriviallyNormedField V := Valued.toNontriviallyNormedField V (WithZero (Multiplicative ℤ))
  let : CharZero V := Algebra.charZero_of_charZero F _
  let f := algebraMap F V
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding f
  obtain ⟨a,ha,han⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have small : ∃ x : F, x ≠ 0 ∧ ‖f x‖ < 1 :=
    ⟨a, by exact_mod_cast han, (FinitePlace.norm_lt_one_iff_mem F v a).mpr ha⟩
  obtain ⟨P,hP⟩ := spectral_coset_sha_witness f L q j hj comm e small E z hz
  let W := IntermediateField.adjoin V (Set.range (fun x : L => j (q.out x)))
  refine ⟨P,fun h fix => ?_⟩
  have hg : q.out⁻¹ * (r h * q.out) ∈ L.fixingSubgroup := by
    apply QuotientGroup.eq.mp
    change (QuotientGroup.mk q.out : _ ⧸ L.fixingSubgroup) =
      r h • (QuotientGroup.mk q.out : _ ⧸ L.fixingSubgroup)
    simpa only [Quotient.out_eq] using fix.symm
  have hw : h ∈ W.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff W _).mpr
    intro x hx
    refine IntermediateField.adjoin_induction V (p := fun y _ => h.toAlgHom y = y)
      ?_ h.toAlgHom.commutes ?_ ?_ ?_ hx
    · rintro _ ⟨y,rfl⟩
      rw [←comm]
      exact congrArg j (q.out.symm_apply_eq.mp
        ((IntermediateField.mem_fixingSubgroup_iff L _).mp hg _ y.prop))
    · intro a b _ _ ha hb
      rw [map_add,ha,hb]
    · intro a _ ha
      rw [map_inv₀,ha]
    · intro a b _ _ ha hb
      rw [map_mul,ha,hb]
  exact hP ⟨h,hw⟩

end DyadicDescent
#print axioms DyadicDescent.adic_coset_sha_witness

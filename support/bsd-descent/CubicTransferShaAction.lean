import TransferLiftCube
import BaseChangeShaHom

/-! The transfer-compatible lift acts with cube one on the upstairs Sha. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve

theorem cubic_transfer_sha_action {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [hn : L.fixingSubgroup.Normal]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) (period : ∀ x, σ (σ (σ x)) = x) :
    let X := (E.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (b : X ≃+ E.galoisRepresentation) (f : res φ.toMonoidHom X ⟶ X)
      (T : (E.baseChange L).tateShafarevich →+ (E.baseChange L).tateShafarevich),
      (∀ x : L, t x = (σ x : AlgebraicClosure F)) ∧
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h)) ∧
      (∀ h P, b (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (b P)) ∧
      (∀ P : X, b (f.hom P) = E.galoisRepresentation.ρ t (b P)) ∧
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      ∀ x, T (T (T x)) = x := by
  intro X u φ
  obtain ⟨t,b,f,base,conj,hb,bf⟩ := cubic_transfer_coefficient E L e σ period
  have ht : t^3 ∈ L.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff L _).mpr
    intro x hx
    let y : L := ⟨x,hx⟩
    change t (t (t (y : AlgebraicClosure F))) = y
    rw [base,base,base,period]
  let A := E.galoisRepresentation
  let : DistribMulAction (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) A :=
    { smul := fun g x => A.ρ g x
      one_smul := fun x => by change A.ρ (1 : Field.absoluteGaloisGroup F) x = x; rw [map_one]; rfl
      mul_smul := fun g h x => congrArg (fun m : A →L[ℤ] A => m x) (map_mul A.ρ g h)
      smul_zero := fun g => map_zero (A.ρ g)
      smul_add := fun g => map_add (A.ρ g) }
  have third := transfer_lift_cube (J := Field.absoluteGaloisGroup L) L.fixingSubgroup t ht
    u φ conj X f b hb bf
  let D := E.baseChange L
  let R := (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom
  have mem (x : D.tateShafarevich) : R x.val ∈ D.tateShafarevich := by
    let : Algebra L L := σ.toRingHom.toAlgebra
    exact restriction_mem_sha D D f x
  let T := (R.comp D.tateShafarevich.subtype).codRestrict _ mem
  exact ⟨t,b,f,T,base,conj,hb,bf,fun _ => rfl,fun x => Subtype.ext (third x.val)⟩

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_sha_action

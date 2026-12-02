import CubicTransferLift
import OddCoefficientEquiv

/-! A coefficient map for cubic restriction built from the same lift as transfer. -/
namespace DyadicDescent
open CategoryTheory TopRep ContRepresentation WeierstrassCurve

theorem automorphism_transfer_coefficient {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [hn : L.fixingSubgroup.Normal]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) :
    let X := (E.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (b : X ≃+ E.galoisRepresentation) (f : res φ.toMonoidHom X ⟶ X),
      (∀ x : L, t x = (σ x : AlgebraicClosure F)) ∧
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h)) ∧
      (∀ h P, b (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (b P)) ∧
      ∀ P : X, b (f.hom P) = E.galoisRepresentation.ρ t (b P) := by
  intro X u φ
  obtain ⟨t,base,conj⟩ := automorphism_transfer_lift L e σ
  obtain ⟨b,hb⟩ := transfer_geometric_points_equiv E L e
  let p : X →+ X := b.symm.toAddMonoidHom.comp
    ((E.galoisRepresentation.ρ t).toAddMonoidHom.comp b.toAddMonoidHom)
  have bp (P : X) : b (p P) = E.galoisRepresentation.ρ t (b P) := b.apply_symm_apply _
  have law (g : Field.absoluteGaloisGroup L) (P : X) : p (X.ρ (φ g) P) = X.ρ g (p P) := by
    obtain ⟨h,rfl⟩ := u.surjective g
    let k : L.fixingSubgroup := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
    apply b.injective
    rw [bp,←conj h k rfl]
    refine (congrArg (E.galoisRepresentation.ρ t) (hb k P)).trans ?_
    refine Eq.trans ?_ ((hb h (p P)).trans (congrArg (E.galoisRepresentation.ρ h.val) (bp P))).symm
    change (E.galoisRepresentation.ρ t * E.galoisRepresentation.ρ k.val) (b P) =
      (E.galoisRepresentation.ρ h.val * E.galoisRepresentation.ρ t) (b P)
    have eq : t*k.val = h.val*t := by simp [k,mul_assoc]
    exact congrArg (fun m : E.galoisRepresentation →L[ℤ] E.galoisRepresentation => m (b P)) ((map_mul E.galoisRepresentation.ρ t k.val).symm.trans
      ((congrArg E.galoisRepresentation.ρ eq).trans (map_mul E.galoisRepresentation.ρ h.val t)))
  let Y := res φ.toMonoidHom X
  have : DiscreteTopology Y := ⟨rfl⟩
  let cl : Y →L[ℤ] X := ⟨p.toIntLinearMap,continuous_of_discreteTopology⟩
  let f : Y ⟶ X := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup L))
    (show Y.ρ →ⁱL X.ρ from {
      toContinuousLinearMap := cl
      isIntertwining' := fun g => by
        ext P
        exact law g P })
  exact ⟨t,b,f,base,conj,hb,bp⟩

theorem cubic_transfer_coefficient {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [hn : L.fixingSubgroup.Normal]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) (_period : ∀ x, σ (σ (σ x)) = x) :
    let X := (E.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (b : X ≃+ E.galoisRepresentation) (f : res φ.toMonoidHom X ⟶ X),
      (∀ x : L, t x = (σ x : AlgebraicClosure F)) ∧
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹ * h.val * t → u k = φ (u h)) ∧
      (∀ h P, b (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (b P)) ∧
      ∀ P : X, b (f.hom P) = E.galoisRepresentation.ρ t (b P) :=
  automorphism_transfer_coefficient E L e σ

end DyadicDescent
#print axioms DyadicDescent.cubic_transfer_coefficient

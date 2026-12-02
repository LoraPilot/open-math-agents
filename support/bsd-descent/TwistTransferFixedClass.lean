import TwistTransferComparison
import TwistCohomologySign

/-! Anti-invariant first cohomology classes become transfer-fixed on the quadratic twist. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve BSDRootTransport

set_option maxHeartbeats 1200000 in
theorem twist_transfer_fixed_class {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [L.fixingSubgroup.Normal] (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (j : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L)
    (comm : ∀ x, j (e x) = e (t x)) (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L)
    (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0) (d : F) (v : Lˣ)
    (root : (v : L)^2 = algebraMap F L d)
    (sign : j (algebraMap L _ (v : L)) = -algebraMap L _ (v : L))
    [(E.baseChange L).IsElliptic] [((completedSquareTwist E d).baseChange L).IsElliptic] :
    let W := completedSquareTwist E d
    let X := (E.baseChange L).galoisRepresentation
    let Y := (W.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    let c := resIdHom (vcTopRepHom (W.baseChange L) (E.baseChange L) ⟨v,0,0,0⟩
      (twist_root_change E h₁ h₃ d v root))
    let C := (ContinuousCohomology.map (ContinuousMonoidHom.id _) c 1).hom
    (∀ h k : L.fixingSubgroup, k.val = t⁻¹*h.val*t → u k = φ (u h)) →
    ∃ (a : res φ.toMonoidHom X ⟶ X) (b : res φ.toMonoidHom Y ⟶ Y)
      (p : X ≃+ E.galoisRepresentation) (q : Y ≃+ W.galoisRepresentation),
      (∀ h P, p (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (p P)) ∧
      (∀ P : X, p (a.hom P) = E.galoisRepresentation.ρ t (p P)) ∧
      (∀ h P, q (Y.ρ (u h) P) = W.galoisRepresentation.ρ h.val (q P)) ∧
      (∀ P : Y, q (b.hom P) = W.galoisRepresentation.ρ t (q P)) ∧
      ∀ x : continuousCohomology 1 X, (ContinuousCohomology.map φ a 1).hom x = -x →
        (ContinuousCohomology.map φ b 1).hom (C x) = C x := by
  intro W X Y u c C conj
  obtain ⟨p,a,hp,ha,ga⟩ := geometric_transfer_coefficient E L e t j comm φ conj
  obtain ⟨q,b,hq,hb,gb⟩ := geometric_transfer_coefficient W L e t j comm φ conj
  refine ⟨a,b,p,q,hp,ha,hq,hb,fun x anti => ?_⟩
  have law (P : X) : b.hom (c.hom P) = -c.hom (a.hom P) := by
    rw [gb,ga]
    exact twist_geometric_coefficient_sign E h₁ h₃ d v root j sign P
  have eq := twist_cohomology_sign φ a b c law x
  change (ContinuousCohomology.map φ b 1).hom (C x) = -C ((ContinuousCohomology.map φ a 1).hom x) at eq
  simpa only [anti,map_neg,neg_neg] using eq

end DyadicDescent
#print axioms DyadicDescent.twist_transfer_fixed_class

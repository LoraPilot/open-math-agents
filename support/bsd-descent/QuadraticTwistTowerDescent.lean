import TwistTransferFixedClass
import QuadraticFixedHalfDescent

/-! Quadratic descent of an anti-invariant tower to the base-field twist. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve BSDRootTransport

set_option maxHeartbeats 1200000 in
theorem anti_invariant_tower_descends_to_twist {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (j : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L)
    (comm : ∀ x, j (e x) = e (t x)) (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L)
    (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0) (d : F) (v : Lˣ)
    (root : (v : L)^2 = algebraMap F L d)
    (sign : j (algebraMap L _ (v : L)) = -algebraMap L _ (v : L))
    [qf : Fintype (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)]
    (degree : Fintype.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 2)
    (gen : ∀ q : _ ⧸ L.fixingSubgroup, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
    [(E.baseChange L).IsElliptic] [((completedSquareTwist E d).baseChange L).IsElliptic] :
    let W := completedSquareTwist E d
    let X := (E.baseChange L).galoisRepresentation
    let Y := (W.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∀ [DistribMulAction (Field.absoluteGaloisGroup F) W.galoisRepresentation]
      [ContinuousSMul (Field.absoluteGaloisGroup F) W.galoisRepresentation],
      (∀ (g : Field.absoluteGaloisGroup F) (P : W.galoisRepresentation),
        g • P = W.galoisRepresentation.ρ g P) →
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹*h.val*t → u k = φ (u h)) →
      ∃ (a : res φ.toMonoidHom X ⟶ X) (p : X ≃+ E.galoisRepresentation),
        (∀ h P, p (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (p P)) ∧
        (∀ P : X, p (a.hom P) = E.galoisRepresentation.ρ t (p P)) ∧
        ∀ S : ℕ → (E.baseChange L).tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
          (∀ n, S n = 2 • S (n+1)) →
          (ContinuousCohomology.map φ a 1).hom (S 1).val = -(S 1).val →
          ∃ R : ℕ → W.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  intro W X Y u _ _ act conj
  obtain ⟨a,b,p,q,hp,ha,hq,hb,fixed⟩ :=
    twist_transfer_fixed_class E L e t j comm φ h₁ h₃ d v root sign conj
  obtain ⟨f,inj,hf⟩ := sha_embedding_of_point_map (W.baseChange L) (E.baseChange L) _
    (twist_root_change E h₁ h₃ d v root)
  refine ⟨a,p,hp,ha,fun S nz two halves anti => ?_⟩
  apply @quadratic_fixed_half_descent F _ _ W L _ normal _ e qf degree _ _ act t gen φ q b
    conj hq hb (fun n => f (S n))
  · exact fun h => nz (inj (h.trans f.map_zero.symm))
  · rw [← map_nsmul,two,map_zero]
  · intro n
    exact (congrArg f (halves n)).trans (map_nsmul f _ _)
  · rw [hf]
    exact fixed _ anti

end DyadicDescent
#print axioms DyadicDescent.anti_invariant_tower_descends_to_twist

import CyclicTransferDetection
import TransferredShaTower
import CubicTransferCoefficient
import CubicTransferGenerator

/-! Quadratic transfer on coherent Sha towers with a fixed first half. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve DescentPrincipal

set_option maxHeartbeats 1200000 in
theorem quadratic_fixed_half_descent {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional F L] (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [qf : Fintype (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)]
    (degree : Fintype.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 2)
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation), g • P = E.galoisRepresentation.ρ g P) :
    let D := E.baseChange L
    let X := D.galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∀ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
      (gen : ∀ q : _ ⧸ L.fixingSubgroup, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
      (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L)
      (b : X ≃+ E.galoisRepresentation) (f : res φ.toMonoidHom X ⟶ X),
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹*h.val*t → u k = φ (u h)) →
      (∀ h P, b (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (b P)) →
      (∀ P : X, b (f.hom P) = E.galoisRepresentation.ρ t (b P)) →
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) →
        (ContinuousCohomology.map φ f 1).hom (S 1).val = (S 1).val →
        ∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  intro D X u t gen φ b f conj hb bf S nz two halves fixed
  choose z hz using fun n => π_one_surjective D.galoisRepresentation (S n).val
  obtain ⟨y,rep,R,hR,step⟩ := @transferred_sha_tower_with_coefficients F _ _ E L _ _ e qf _ _ act z
    (fun n => hz n ▸ (S n).property) (fun n => (hz n).trans ((congrArg Subtype.val (halves n)).trans (congrArg (2 • ·) (hz (n+1)).symm))) b hb
  have twoz : 2 • π _ 1 (z 0) = 0 := (congrArg (2 • ·) (hz 0)).trans (congrArg Subtype.val two)
  have survives : Fintype.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) • π _ 1 (z 1) ≠ 0 := by
    rw [degree,hz]
    intro h
    apply nz
    rw [halves 0]
    exact Subtype.ext h
  have detects := @fixed_cyclic_transfer_detects_multiple (Field.absoluteGaloisGroup F)
    (Field.absoluteGaloisGroup L) _ _ _ _ _ _ E.galoisRepresentation _ act L.fixingSubgroup normal qf
    D.galoisRepresentation u b (fun h P => (hb h P).trans (act _ _).symm) t gen φ f conj
    (fun P => (bf P).trans (act _ _).symm) (z 1) survives (by rwa [hz]) (y 1) (rep 1)
  have nonzero : R 1 ≠ 0 := fun h => detects ((hR 1).symm.trans (congrArg Subtype.val h))
  by_cases bottom : R 0 = 0
  · exact ⟨fun n => R (n+1),nonzero,(step 0).symm.trans bottom,fun n => step (n+1)⟩
  refine ⟨R,bottom,?_,step⟩
  apply Subtype.ext
  change 2 • (R 0).val = 0
  rw [hR]
  have zQ (g) : inhom E.galoisRepresentation 0 g = 0 := by unfold inhom; rw [map_zero]; rfl
  have zL (g) : inhom D.galoisRepresentation 0 g = 0 := by unfold inhom; rw [map_zero]; rfl
  have zero := @transfer_doubling (Field.absoluteGaloisGroup F) (Field.absoluteGaloisGroup L) _ _ _ _ _ _ E.galoisRepresentation _ act L.fixingSubgroup qf u.toMonoidHom D.galoisRepresentation b.toAddMonoidHom
    (fun h P => (hb h P).trans (act _ _).symm) 0 (z 0) (by rw [map_zero,twoz])
    0 (y 0) (by intro g; simp [cosetTransfer,zQ,zL]) (rep 0)
  simpa using zero.symm

/-- The nonidentity automorphism of a quadratic extension admits transfer
coefficients for which a fixed first half descends the tower. -/
theorem quadratic_automorphism_fixed_half_descent {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L]
    (degree : Module.finrank F L = 2) (σ : L ≃ₐ[F] L) (nonid : σ ≠ 1)
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P) :
    let D := E.baseChange L
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation,
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) →
        (ContinuousCohomology.map φ f 1).hom (S 1).val = (S 1).val →
        ∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  intro D φ
  let e := intermediateClosureEquiv L
  obtain ⟨t,b,f,base,conj,hb,bf⟩ := automorphism_transfer_coefficient E L e σ
  let : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  have card := (IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure F) L).symm.trans degree
  have cardQ : Nat.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 2 := card
  let : Finite (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) :=
    Nat.finite_of_card_ne_zero (by rw [cardQ]; decide)
  let qf := Fintype.ofFinite (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)
  have gen : ∀ q : _ ⧸ L.fixingSubgroup, ∃ n : ℕ, (QuotientGroup.mk t)^n = q := by
    intro q
    apply mem_powers_of_prime_card (p := 2) card
    intro eq
    have fix := (IntermediateField.mem_fixingSubgroup_iff L t).mp ((QuotientGroup.eq_one_iff _).mp eq)
    apply nonid
    exact AlgEquiv.ext fun x => Subtype.ext ((base x).symm.trans (fix x x.prop))
  exact ⟨f,@quadratic_fixed_half_descent F _ _ E L _ normal _ e qf
    (by rw [← Nat.card_eq_fintype_card,cardQ]) _ _ act t gen φ b f conj hb bf⟩

end DyadicDescent
#print axioms DyadicDescent.quadratic_fixed_half_descent
#print axioms DyadicDescent.quadratic_automorphism_fixed_half_descent

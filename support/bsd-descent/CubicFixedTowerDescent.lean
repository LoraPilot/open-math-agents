import TransferredShaTower
import FixedCyclicTransfer
import CubicTransferShaAction
import CubicTransferGenerator

/-! A fixed nonzero bottom in a cyclic cubic Sha tower survives transfer to the base number field. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve DescentPrincipal

set_option maxHeartbeats 1200000 in
theorem cubic_fixed_tower_descent {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional F L] (degree : Module.finrank F L = 3)
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[F] L) (nonid : σ ≠ 1) (period : ∀ x, σ (σ (σ x)) = x)
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation), g • P = E.galoisRepresentation.ρ g P) :
    let D := E.baseChange L
    ∃ T : D.tateShafarevich →+ D.tateShafarevich, (∀ x, T (T (T x)) = x) ∧
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) → T (S 0) = S 0 →
        ∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  intro D
  obtain ⟨t,b,f,T,base,conj,hb,bf,compat,third⟩ := cubic_transfer_sha_action E L e σ period
  refine ⟨T,third,fun S nz two halves fixed => ?_⟩
  let u := L.fixingSubgroupEquiv.trans e.autCongr
  obtain ⟨card,gen⟩ := @cubic_transfer_generator F _ _ L normal degree σ nonid t base
  have cardQ : Nat.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 3 := card
  let : Finite (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) := Nat.finite_of_card_ne_zero (show Nat.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) ≠ 0 by rw [cardQ]; decide)
  let quotientFintype := Fintype.ofFinite (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)
  have odd : Odd (Fintype.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)) := by rw [←Nat.card_eq_fintype_card,cardQ]; decide
  choose z hz using fun n => π_one_surjective D.galoisRepresentation (S n).val
  obtain ⟨y,rep,R,hR,step⟩ := @transferred_sha_tower_with_coefficients F _ _ E L _ _ e quotientFintype _ _ act z
    (fun n => hz n ▸ (S n).property) (fun n => (hz n).trans ((congrArg Subtype.val (halves n)).trans (congrArg (2 • ·) (hz (n+1)).symm))) b hb
  have twoz : 2 • π _ 1 (z 0) = 0 := (congrArg (2 • ·) (hz 0)).trans (congrArg Subtype.val two)
  have detects := @fixed_cyclic_transfer_ne_zero (Field.absoluteGaloisGroup F) (Field.absoluteGaloisGroup L) _ _ _ _ _ _ E.galoisRepresentation _ act L.fixingSubgroup normal quotientFintype odd D.galoisRepresentation
    u b (fun h P => (hb h P).trans (act _ _).symm) t gen _ f conj
    (fun P => (bf P).trans (act _ _).symm) (z 0)
    (fun h => nz (Subtype.ext ((hz 0).symm.trans h))) twoz
    (by rw [hz,←compat,fixed]) (y 0) (rep 0)
  refine ⟨R,fun h => detects ((hR 0).symm.trans (congrArg Subtype.val h)),?_,step⟩
  apply Subtype.ext
  change 2 • (R 0).val = 0
  rw [hR]
  have zQ (g) : inhom E.galoisRepresentation 0 g = 0 := by unfold inhom; rw [map_zero]; rfl
  have zL (g) : inhom D.galoisRepresentation 0 g = 0 := by unfold inhom; rw [map_zero]; rfl
  have zero := @transfer_doubling (Field.absoluteGaloisGroup F) (Field.absoluteGaloisGroup L) _ _ _ _ _ _ E.galoisRepresentation _ act L.fixingSubgroup quotientFintype u.toMonoidHom D.galoisRepresentation b.toAddMonoidHom
    (fun h P => (hb h P).trans (act _ _).symm) 0 (z 0) (by rw [map_zero,twoz])
    0 (y 0) (by intro g; simp [cosetTransfer,zQ,zL]) (rep 0)
  simpa using zero.symm

end DyadicDescent
#print axioms DyadicDescent.cubic_fixed_tower_descent

import AdicTransferClass
import ArchimedeanDouble
import OddCoefficientEquiv
import TransferDoubling
import TransferContinuity

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve DescentPrincipal

private noncomputable abbrev fixing {F : Type} [Field F] (L : IntermediateField F (AlgebraicClosure F)) :
    Subgroup (Field.absoluteGaloisGroup F) := L.fixingSubgroup

/-- For a tower on the base-changed curve, every sequence of registered coset
transfer lifts defines a compatible tower in the original curve's Sha. -/
private theorem assemble_transferred_sha_tower {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [Fintype (Field.absoluteGaloisGroup F ⧸ fixing L)]
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P)
    (z : ℕ → cocycles (E.baseChange L).galoisRepresentation 1)
    (hz : ∀ n, π _ 1 (z n) ∈ (E.baseChange L).tateShafarevich)
    (step : ∀ n, π _ 1 (z n) = 2 • π _ 1 (z (n+1)))
    (b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation)
    (hb : ∀ (h : L.fixingSubgroup) P,
      b ((E.baseChange L).galoisRepresentation.ρ ((L.fixingSubgroupEquiv.trans e.autCongr) h) P) =
        E.galoisRepresentation.ρ h.val (b P)) :
      ∀ y : ℕ → cocycles E.galoisRepresentation 1,
      (∀ n g, inhom _ (y n) g = cosetTransfer (fixing L)
        (fun h => b (inhom _ (z n) ((L.fixingSubgroupEquiv.trans e.autCongr)
          h))) g) →
      ∃ S : ℕ → E.tateShafarevich, (∀ n, (S n).val = π _ 1 (y n)) ∧
        ∀ n, S n = 2 • S (n+1) := by
  intro y rep
  let u := L.fixingSubgroupEquiv.trans e.autCongr
  have dbl (n : ℕ) : π _ 1 (y n) = 2 • π _ 1 (y (n+1)) :=
    transfer_doubling E.galoisRepresentation act (G := Field.absoluteGaloisGroup F) (J := Field.absoluteGaloisGroup L)
      L.fixingSubgroup u.toMonoidHom _ b.toAddMonoidHom
      (fun h P => (hb h P).trans (act h.val _).symm)
      _ _ (step n) _ _ (rep n) (rep (n+1))
  have mem (n : ℕ) : π _ 1 (y n) ∈ E.tateShafarevich := by
    constructor
    · rw [dbl]
      exact double_mem_infinite_local _ _
    · exact adic_transfer_class L e _ (z n) (hz n) E.galoisRepresentation act
        b.toAddMonoidHom hb (y n) (rep n)
  exact ⟨fun n => ⟨_,mem n⟩,fun _ => rfl,fun n => Subtype.ext (dbl n)⟩

/-- For a tower on the base-changed curve, every sequence of registered coset
transfer lifts defines a compatible tower in the original curve's Sha. -/
theorem transferred_sha_tower {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [Fintype (Field.absoluteGaloisGroup F ⧸ fixing L)]
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P)
    (z : ℕ → cocycles (E.baseChange L).galoisRepresentation 1)
    (hz : ∀ n, π _ 1 (z n) ∈ (E.baseChange L).tateShafarevich)
    (step : ∀ n, π _ 1 (z n) = 2 • π _ 1 (z (n+1))) :
    ∃ b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation,
      ∀ y : ℕ → cocycles E.galoisRepresentation 1,
      (∀ n g, inhom _ (y n) g = cosetTransfer (fixing L)
        (fun h => b (inhom _ (z n) ((L.fixingSubgroupEquiv.trans e.autCongr)
          h))) g) →
      ∃ S : ℕ → E.tateShafarevich, (∀ n, (S n).val = π _ 1 (y n)) ∧
        ∀ n, S n = 2 • S (n+1) := by
  obtain ⟨b,hb⟩ := transfer_geometric_points_equiv E L e
  exact ⟨b,assemble_transferred_sha_tower E L e act z hz step b hb⟩

/-- For a tower on the base-changed curve, the continuous coset sums admit
registered representatives defining a compatible tower in the original curve's Sha. -/
theorem transferred_sha_tower_with_coefficients {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [Fintype (Field.absoluteGaloisGroup F ⧸ fixing L)]
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P)
    (z : ℕ → cocycles (E.baseChange L).galoisRepresentation 1)
    (hz : ∀ n, π _ 1 (z n) ∈ (E.baseChange L).tateShafarevich)
    (step : ∀ n, π _ 1 (z n) = 2 • π _ 1 (z (n+1)))
    (b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation)
    (hb : ∀ (h : L.fixingSubgroup) P,
      b ((E.baseChange L).galoisRepresentation.ρ ((L.fixingSubgroupEquiv.trans e.autCongr) h) P) =
        E.galoisRepresentation.ρ h.val (b P)) :
      ∃ y : ℕ → cocycles E.galoisRepresentation 1,
      (∀ n g, inhom _ (y n) g = cosetTransfer (fixing L)
        (fun h => b (inhom _ (z n) ((L.fixingSubgroupEquiv.trans e.autCongr)
          h))) g) ∧
      ∃ S : ℕ → E.tateShafarevich, (∀ n, (S n).val = π _ 1 (y n)) ∧
        ∀ n, S n = 2 • S (n+1) := by
  let u := L.fixingSubgroupEquiv.trans e.autCongr
  let c (n : ℕ) (h : fixing L) := b (inhom _ (z n) (u h))
  have reps (n : ℕ) : ∃ y : cocycles E.galoisRepresentation 1,
      ∀ g, inhom _ y g = cosetTransfer (fixing L) (c n) g := by
    let : DiscreteTopology (E.baseChange L).galoisRepresentation := ⟨rfl⟩
    apply exists_transfer_representative E.galoisRepresentation act (fixing L) (show IsOpen (fixing L : Set (Field.absoluteGaloisGroup F)) from L.fixingSubgroup_isOpen)
    · exact (continuous_of_discreteTopology (f := b)).comp
        ((continuous_inhom (z n)).comp (continuous_transfer_identification L e))
    · intro h k
      exact (congrArg (fun t => b (inhom _ (z n) t)) (u.map_mul h k)).trans
        ((congrArg b (inhom_mul (z n) (u h) (u k))).trans
          ((b.map_add _ _).trans (congrArg (c n h + ·)
            ((hb h _).trans (act h.val _).symm))))
  choose y hy using reps
  exact ⟨y,hy,assemble_transferred_sha_tower E L e act z hz step b hb y hy⟩

theorem exists_transferred_sha_tower {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [FiniteDimensional F L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    [Fintype (Field.absoluteGaloisGroup F ⧸ fixing L)]
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P)
    (z : ℕ → cocycles (E.baseChange L).galoisRepresentation 1)
    (hz : ∀ n, π _ 1 (z n) ∈ (E.baseChange L).tateShafarevich)
    (step : ∀ n, π _ 1 (z n) = 2 • π _ 1 (z (n+1))) :
    ∃ b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation,
      ∃ y : ℕ → cocycles E.galoisRepresentation 1,
      (∀ n g, inhom _ (y n) g = cosetTransfer (fixing L)
        (fun h => b (inhom _ (z n) ((L.fixingSubgroupEquiv.trans e.autCongr)
          h))) g) ∧
      ∃ S : ℕ → E.tateShafarevich, (∀ n, (S n).val = π _ 1 (y n)) ∧
        ∀ n, S n = 2 • S (n+1) := by
  obtain ⟨b,hb⟩ := transfer_geometric_points_equiv E L e
  exact ⟨b,transferred_sha_tower_with_coefficients E L e act z hz step b hb⟩

end DyadicDescent
#print axioms DyadicDescent.transferred_sha_tower
#print axioms DyadicDescent.exists_transferred_sha_tower

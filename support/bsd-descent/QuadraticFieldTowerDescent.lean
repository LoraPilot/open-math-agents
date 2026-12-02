import QuadraticCurveOrTwist
import QuadraticTwistParameter
import KernelLift

/-! Quadratic descent with the twist and lift constructed from the field. -/
namespace DyadicDescent
open WeierstrassCurve

set_option maxHeartbeats 1600000 in
theorem quadratic_tower_descends_for_root {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (degree : Module.finrank F L = 2)
    (d : F) (v : Lˣ) (root : (v : L)^2 = algebraMap F L d)
    (outside : (v : L) ∉ Set.range (algebraMap F L)) :
    ∀ S : ℕ → (E.baseChange L).tateShafarevich,
      S 0 ≠ 0 → 2 • S 0 = 0 → (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∃ R : ℕ → (completedSquareTwist E d).tateShafarevich,
        R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  let : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  let : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp normal
  have moved : ¬ ∀ σ : L ≃ₐ[F] L, σ (v : L) = (v : L) :=
    fun h => outside ((IsGalois.mem_range_algebraMap_iff_fixed _).mpr h)
  obtain ⟨σ,move⟩ := Classical.not_forall.mp moved
  have nonid : σ ≠ 1 := fun h => move (h ▸ rfl)
  have squares : σ (v : L)^2 = (v : L)^2 := by rw [← map_pow,root,σ.commutes]
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp squares).resolve_left move
  let e := intermediateClosureEquiv L
  obtain ⟨t,base,conj⟩ := automorphism_transfer_lift L e σ
  let j := (e.restrictScalars F).autCongr t
  have comm (x) : j (e x) = e (t x) := by
    change e (t (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  have sign : j (algebraMap L _ (v : L)) = -algebraMap L _ (v : L) := by
    rw [← e.commutes,comm]
    change e (t ((v : L) : AlgebraicClosure F)) = _
    rw [base,neg]
    change e (algebraMap L _ (-(v : L))) = _
    rw [e.commutes,map_neg,e.commutes]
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
  let W := completedSquareTwist E d
  let C : VariableChange L := ⟨v,0,0,0⟩
  have eq : C⁻¹ • E.baseChange L = W.baseChange L := by
    rw [← twist_root_change E h₁ h₃ d v root]
    exact inv_smul_smul C _
  let : (E.baseChange L).IsElliptic := ⟨by
    change IsUnit (E.map _).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _⟩
  let : (W.baseChange L).IsElliptic := eq ▸ (inferInstance : (C⁻¹ • E.baseChange L).IsElliptic)
  let A := E.galoisRepresentation
  let : DistribMulAction (Field.absoluteGaloisGroup F) A :=
    { smul := fun g x => A.ρ g x
      one_smul := fun x => by change A.ρ (1 : Field.absoluteGaloisGroup F) x = x; rw [map_one]; rfl
      mul_smul := fun g h x => congrArg (fun m : A →L[ℤ] A => m x) (map_mul A.ρ g h)
      smul_zero := fun g => map_zero (A.ρ g)
      smul_add := fun g => map_add (A.ρ g) }
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul (Field.absoluteGaloisGroup F) A :=
    ⟨continuous_prod_of_discrete_right.mpr (fun x => IsogenyFiber.orbit_continuous E x)⟩
  let A := W.galoisRepresentation
  let : DistribMulAction (Field.absoluteGaloisGroup F) A :=
    { smul := fun g x => A.ρ g x
      one_smul := fun x => by change A.ρ (1 : Field.absoluteGaloisGroup F) x = x; rw [map_one]; rfl
      mul_smul := fun g h x => congrArg (fun m : A →L[ℤ] A => m x) (map_mul A.ρ g h)
      smul_zero := fun g => map_zero (A.ρ g)
      smul_add := fun g => map_add (A.ρ g) }
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul (Field.absoluteGaloisGroup F) A :=
    ⟨continuous_prod_of_discrete_right.mpr (fun x => IsogenyFiber.orbit_continuous W x)⟩
  exact quadratic_tower_curve_or_twist E L e t j comm σ h₁ h₃ d v root sign
    (by rw [← Nat.card_eq_fintype_card,cardQ]) gen (fun _ _ => rfl) (fun _ _ => rfl) conj

theorem quadratic_tower_descends_with_signed_root {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (degree : Module.finrank F L = 2) :
    ∃ (d : F) (v : Lˣ) (σ : L ≃ₐ[F] L), (v : L)^2 = algebraMap F L d ∧
      σ (v : L) = -(v : L) ∧ d ≠ 0 ∧ ∀ S : ℕ → (E.baseChange L).tateShafarevich,
      S 0 ≠ 0 → 2 • S 0 = 0 → (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∃ R : ℕ → (completedSquareTwist E d).tateShafarevich,
        R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  let : IsGalois F (AlgebraicClosure F) := IsGalois.mk
  let : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).mp normal
  obtain ⟨σ,d,v,_,nd,root,neg⟩ := quadratic_twist_parameter degree
  refine ⟨d,v,σ,root,neg,nd,quadratic_tower_descends_for_root E h₁ h₃ L degree d v root ?_⟩
  rintro ⟨x,hx⟩
  have fixed : σ (v : L) = (v : L) := by rw [← hx,σ.commutes]
  exact v.ne_zero (by linear_combination (fixed.symm.trans neg) / 2)

theorem quadratic_tower_descends_to_curve_or_twist {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (degree : Module.finrank F L = 2) :
    ∃ d : F, d ≠ 0 ∧ ∀ S : ℕ → (E.baseChange L).tateShafarevich,
      S 0 ≠ 0 → 2 • S 0 = 0 → (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∃ R : ℕ → (completedSquareTwist E d).tateShafarevich,
        R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  obtain ⟨d,_,_,_,_,nd,h⟩ := quadratic_tower_descends_with_signed_root E h₁ h₃ L degree
  exact ⟨d,nd,h⟩

end DyadicDescent
#print axioms DyadicDescent.quadratic_tower_descends_to_curve_or_twist

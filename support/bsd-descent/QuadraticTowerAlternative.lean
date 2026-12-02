import QuadraticFixedHalfDescent
import QuadraticTraceTower
import TransferLiftSquare
import BaseChangeShaHom

/-! Quadratic transfer descends the invariant tower and isolates the anti-invariant case. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve

set_option maxHeartbeats 1200000 in
theorem quadratic_tower_base_or_anti_invariant {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L]
    (degree : Module.finrank F L = 2) (σ : L ≃ₐ[F] L) (nonid : σ ≠ 1)
    [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
      g • P = E.galoisRepresentation.ρ g P) :
    let D := E.baseChange L
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) →
        (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
        ∃ U : ℕ → D.tateShafarevich, U 0 ≠ 0 ∧ 2 • U 0 = 0 ∧
          (∀ n, U n = 2 • U (n+1)) ∧ ∀ n, T (U n) = -U n := by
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
  have ht : t^2 ∈ L.fixingSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' L.fixingSubgroup) (t^2) = 1
    rw [map_pow,← cardQ]
    exact pow_card_eq_one'
  let u := L.fixingSubgroupEquiv.trans e.autCongr
  let : DistribMulAction (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) E.galoisRepresentation :=
    inferInstanceAs (DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation)
  have sq := transfer_lift_square (J := Field.absoluteGaloisGroup L) L.fixingSubgroup t ht
    u φ conj D.galoisRepresentation f b (fun h P => (hb h P).trans (act _ _).symm)
    (fun P => (bf P).trans (act _ _).symm)
  let R := (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom
  have mem (x : D.tateShafarevich) : R x.val ∈ D.tateShafarevich := by
    let : Algebra L L := σ.toRingHom.toAlgebra
    exact restriction_mem_sha D D f x
  let T := (R.comp D.tateShafarevich.subtype).codRestrict _ mem
  refine ⟨f,T,fun _ => rfl,fun S nz two halves => ?_⟩
  obtain ⟨g,j,_,ng,tg,step,sign⟩ := quadratic_trace_tower T
    (fun x => Subtype.ext (sq x.val)) S nz two (fun n => (halves n).symm)
  let U := fun n => g (S (j+n))
  have start : U 0 ≠ 0 := by simpa [U] using ng
  have bot : 2 • U 0 = 0 := by simpa [U] using tg
  cases sign with
  | inl fixed =>
    apply Or.inl
    apply @quadratic_fixed_half_descent F _ _ E L _ normal _ e qf
      (by rw [← Nat.card_eq_fintype_card,cardQ]) _ _ act t gen φ b f conj hb bf U start bot
      (fun n => (step n).symm)
    exact congrArg Subtype.val ((fixed _).2)
  | inr neg => exact Or.inr ⟨U,start,bot,fun n => (step n).symm,fun n => (neg _).2⟩

end DyadicDescent
#print axioms DyadicDescent.quadratic_tower_base_or_anti_invariant

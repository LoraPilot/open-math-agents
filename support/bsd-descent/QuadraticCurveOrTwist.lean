import QuadraticTwistTowerDescent
import QuadraticTowerAlternative

/-! A tower over a quadratic splitting field descends to the curve or its twist. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep WeierstrassCurve

set_option maxHeartbeats 1200000 in
theorem quadratic_tower_curve_or_twist {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L] (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (j : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L)
    (comm : ∀ x, j (e x) = e (t x)) (σ : L ≃ₐ[F] L)
    (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0) (d : F) (v : Lˣ)
    (root : (v : L)^2 = algebraMap F L d)
    (sign : j (algebraMap L _ (v : L)) = -algebraMap L _ (v : L))
    [qf : Fintype (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup)]
    (degree : Fintype.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 2)
    (gen : ∀ q : _ ⧸ L.fixingSubgroup, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
    [(E.baseChange L).IsElliptic] [((completedSquareTwist E d).baseChange L).IsElliptic] :
    let W := completedSquareTwist E d
    let X := (E.baseChange L).galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    ∀ [DistribMulAction (Field.absoluteGaloisGroup F) E.galoisRepresentation]
      [ContinuousSMul (Field.absoluteGaloisGroup F) E.galoisRepresentation]
      [DistribMulAction (Field.absoluteGaloisGroup F) W.galoisRepresentation]
      [ContinuousSMul (Field.absoluteGaloisGroup F) W.galoisRepresentation],
      (∀ (g : Field.absoluteGaloisGroup F) (P : E.galoisRepresentation),
        g • P = E.galoisRepresentation.ρ g P) →
      (∀ (g : Field.absoluteGaloisGroup F) (P : W.galoisRepresentation),
        g • P = W.galoisRepresentation.ρ g P) →
      (∀ h k : L.fixingSubgroup, k.val = t⁻¹*h.val*t → u k = φ (u h)) →
      ∀ S : ℕ → (E.baseChange L).tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) →
        (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
        (∃ R : ℕ → W.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) := by
  intro W X φ u _ _ _ _ act actW conj S nz two halves
  obtain ⟨f,b,hb,bf,anti⟩ := anti_invariant_tower_descends_to_twist E L e t j comm φ
    h₁ h₃ d v root sign degree gen actW conj
  let D := E.baseChange L
  have cardQ : Nat.card (Field.absoluteGaloisGroup F ⧸ L.fixingSubgroup) = 2 := by
    rwa [Nat.card_eq_fintype_card]
  have ht : t^2 ∈ L.fixingSubgroup := by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' L.fixingSubgroup) (t^2) = 1
    rw [map_pow,← cardQ]
    exact pow_card_eq_one'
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
  obtain ⟨g,j,_,ng,tg,step,branch⟩ := quadratic_trace_tower T
    (fun x => Subtype.ext (sq x.val)) S nz two (fun n => (halves n).symm)
  let U := fun n => g (S (j+n))
  have start : U 0 ≠ 0 := by simpa [U] using ng
  have bot : 2 • U 0 = 0 := by simpa [U] using tg
  cases branch with
  | inl fixed =>
    apply Or.inl
    apply @quadratic_fixed_half_descent F _ _ E L _ normal _ e qf
      (by rw [← Nat.card_eq_fintype_card,cardQ]) _ _ act t gen φ b f conj hb bf U start bot
      (fun n => (step n).symm)
    exact congrArg Subtype.val ((fixed _).2)
  | inr neg =>
    apply Or.inr (anti U start bot (fun n => (step n).symm) ?_)
    exact congrArg Subtype.val ((neg _).2)

end DyadicDescent
#print axioms DyadicDescent.quadratic_tower_curve_or_twist

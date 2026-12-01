import ConjugateShaRestriction

/-! The cube of the closure lift used by absolute restriction is an inner witness. -/
namespace DyadicDescent
open WeierstrassCurve.Affine

theorem cubic_restriction_lift {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (j : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K) (a : Field.absoluteGaloisGroup K),
      (∀ x, j (algebraMap K _ x) = algebraMap K _ (σ x)) ∧
      (∀ (g : Field.absoluteGaloisGroup K) x, j ((φ g).toAlgHom x) = g.toAlgHom (j x)) ∧
      (∀ x, j (j (j x)) = a.toAlgHom x) ∧ (∀ g, a * φ (φ (φ g)) = g * a) := by
  intro φ
  obtain ⟨b,hb,comm⟩ := IsogenyFiber.restriction_embedding σ.toRingHom
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let j := AlgEquiv.ofBijective b.toRatAlgHom
    ((inferInstance : Algebra.IsAlgebraic ℚ (AlgebraicClosure K)).algHom_bijective₂
      b.toRatAlgHom (AlgHom.id ℚ _)).1
  let a : Field.absoluteGaloisGroup K :=
    { (j.trans j).trans j with
      commutes' := fun x => by
        change b (b (b (algebraMap K _ x))) = _
        rw [hb,hb,hb]
        exact congrArg (algebraMap K _) (period x) }
  refine ⟨j,a,hb,comm,fun _ => rfl,fun g => ?_⟩
  apply AlgEquiv.ext
  intro x
  change b (b (b ((φ (φ (φ g))).toAlgHom x))) = g.toAlgHom (b (b (b x)))
  exact (congrArg (fun y => b (b y)) (comm (φ (φ g)) x)).trans
    ((congrArg b (comm (φ g) (b x))).trans (comm g (b (b x))))

end DyadicDescent
#print axioms DyadicDescent.cubic_restriction_lift

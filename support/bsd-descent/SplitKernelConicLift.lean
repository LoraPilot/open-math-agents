import KernelConicLift

/-! Square coefficients give unconditional global norm witnesses on either descent model. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology

theorem square_coefficient_dual_lift {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (sq : IsSquare b)
    (S : (descentModel a b).tateShafarevich) (kill : descentShaHom a b hb hd S=0) :
    ∃ z : cocycles (descentModel (-2*a) (a^2-4*b)).galoisRepresentation 1,
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom (π _ 1 z)=S.val := by
  obtain ⟨B,root⟩ := sq
  refine forward_sha_has_dual_h1_lift_of_norm_principle a b hb hd ?_ S kill
  intro r _ _ _
  exact ⟨B,0,by simp [root,pow_two]⟩

theorem split_discriminant_second_lift {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (sq : IsSquare (a^2-4*b))
    (S : (descentModel (-2*a) (a^2-4*b)).tateShafarevich)
    (kill : descentDualShaHom a b hb hd S=0) :
    let A := -2*a
    let B := a^2-4*b
    ∃ (disc : A^2-4*B ≠ 0) (z : cocycles (descentModel (-2*A) (A^2-4*B)).galoisRepresentation 1),
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation A B hd disc) 1).hom (π _ 1 z)=S.val := by
  intro A B
  have disc : A^2-4*B ≠ 0 := by
    rw [show A^2-4*B=16*b by dsimp [A,B]; ring]
    exact mul_ne_zero (by norm_num) hb
  have hk : S ∈ (descentShaHom A B hd disc).ker := (SetLike.ext_iff.mp (dual_sha_kernel_eq_second a b hb hd disc) S).mp kill
  exact ⟨disc,square_coefficient_dual_lift A B hd disc sq S hk⟩

end DyadicDescent
#print axioms DyadicDescent.split_discriminant_second_lift

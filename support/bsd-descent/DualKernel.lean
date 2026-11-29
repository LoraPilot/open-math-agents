import DualSha
import PointComposition

namespace IsogenyFiber
open WeierstrassCurve.Affine
open scoped Classical

private abbrev C := AlgebraicClosure ℚ

private theorem double_surjective {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (a : K) (ha : a ≠ 0) (P : (curve a).Point) : ∃ R, R+R=P := by
  have inj : Function.Injective (scaleDoubleModel a ha) := by
    intro A B eq
    cases A <;> cases B <;> simp_all [scaleDoubleModel,Point.some.injEq]
  obtain ⟨Q,hQ⟩ := twoIsogeny_surjective (-4*a) (mul_ne_zero (by norm_num) ha) (scaleDoubleModel a ha P)
  obtain ⟨R,rfl⟩ := twoIsogeny_surjective a ha Q
  exact ⟨R,inj ((dual_composition_points a ha R).symm.trans hQ)⟩

theorem normalizedDual_surjective (a : ℚ) (ha : a ≠ 0) : Function.Surjective (normalizedDual a ha) := by
  intro P
  let e := castPoints (srcCurve a)
  obtain ⟨R,h⟩ := double_surjective (a : C) (by exact_mod_cast ha) (e P)
  refine ⟨geometricHom a ha (e.symm R),?_⟩
  rw [normalizedDual_comp,← map_add,h,e.symm_apply_apply]

theorem native_origin_smooth (a : ℚ) (ha : a ≠ 0) :
    ((curve a).baseChange C).Nonsingular 0 0 := by
  rw [srcCurve]
  exact smooth _ (by exact_mod_cast ha) ((on_curve _ _ _).mpr (by ring))

theorem normalizedDual_kernel (a : ℚ) (ha : a ≠ 0)
    (T : ((curve (-4*a)).baseChange C).Nonsingular 0 0) (Q) :
    normalizedDual a ha Q = 0 ↔ Q = 0 ∨ Q = Point.some 0 0 T := by
  obtain ⟨P,rfl⟩ := geometric_surjective a ha Q
  rw [normalizedDual_comp]
  cases P with
  | zero => change (0:((curve a).baseChange C).Point)+0=0 ↔ geometricHom a ha 0=0 ∨ _; simp
  | some x y h =>
    have eq : (curve (a : C)).Equation x y := srcCurve a ▸ h.1
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa using (on_curve _ _ _).mp eq
      subst y
      have hP := (geometric_kernel a ha h _).mpr (Or.inr rfl)
      rw [hP,Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map])]
      simp
    obtain ⟨_,hP⟩ := geometric_some a ha x y h hx
    rw [hP]
    have neg : ((curve a).baseChange C).negY x y = -y := by
      simp [WeierstrassCurve.Affine.negY,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    by_cases hy : y=0
    · subst y
      have ix : imageX (a : C) x = 0 := by simpa using square_of_image _ _ _ hx eq
      rw [Point.add_self_of_Y_eq (by rw [neg,neg_zero])]
      simp [ix,imageY]
    · have hn : y ≠ ((curve a).baseChange C).negY x y := by
        rw [neg]; intro e; apply hy; linear_combination e/2
      have ix : imageX (a : C) x ≠ 0 := by rw [square_of_image _ _ _ hx eq]; positivity
      rw [Point.add_self_of_Y_ne hn]
      simp [Point.some.injEq,ix]

theorem dual_kernel_eq_second_isogeny (a : ℚ) (ha : a ≠ 0) :
    (normalizedDual a ha).ker =
      (geometricHom (-4*a) (mul_ne_zero (by norm_num) ha)).ker := by
  ext Q
  let T := native_origin_smooth (-4*a) (mul_ne_zero (by norm_num) ha)
  exact (normalizedDual_kernel a ha T Q).trans ((geometric_kernel _ _ T Q).symm)

end IsogenyFiber
#print axioms IsogenyFiber.normalizedDual_kernel

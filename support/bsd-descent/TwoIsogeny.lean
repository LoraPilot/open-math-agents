import IsogenyFiber
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace IsogenyFiber
open WeierstrassCurve.Affine
open scoped Classical

variable {K : Type*} [Field K] [CharZero K]

noncomputable def twoIsogeny (a : K) (ha : a ≠ 0) :
    (curve a).Point → (curve (-4*a)).Point
  | .zero => 0
  | .some x y h => if hx : x=0 then 0 else
      .some (imageX a x) (imageY a x y)
        (smooth _ (mul_ne_zero (by norm_num) ha) (maps_to_dual a x y hx h.1))

theorem twoIsogeny_kernel (a : K) (ha : a ≠ 0) (P : (curve a).Point) :
    twoIsogeny a ha P = 0 ↔ P=0 ∨ P=kernelPoint a ha := by
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
  | some x y h =>
    have eq := (on_curve _ _ _).mp h.1
    by_cases hx : x=0
    · have hy : y=0 := by simpa [hx] using eq
      subst x; subst y; simp [twoIsogeny,kernelPoint]
    · simp [twoIsogeny,hx,kernelPoint,Point.some.injEq]

theorem twoIsogeny_surjective [IsAlgClosed K] (a : K) (ha : a ≠ 0) :
    Function.Surjective (twoIsogeny a ha) := by
  intro P
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some X Y h =>
    by_cases hx : X=0
    · subst X
      have hy : Y=0 := by simpa using (on_curve _ _ _).mp h.1
      subst Y
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (by decide : 0<2)
      have xn : x ≠ 0 := fun h => ha (by simp [h] at hx; exact hx)
      have e : (curve a).Equation x 0 := by rw [on_curve]; linear_combination -x*hx
      refine ⟨.some x 0 (smooth a ha e),?_⟩
      simp only [twoIsogeny,dif_neg xn,Point.some.injEq,imageX,imageY,zero_mul,and_true]
      field_simp [xn]; linear_combination hx
    · obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq X (by decide : 0<2)
      have tn : t ≠ 0 := fun h => hx (by simpa [h] using ht.symm)
      obtain ⟨x,y,xn,e,ix,iy,_⟩ := fiber a X Y t ha tn ht.symm h.1
      exact ⟨.some x y (smooth _ ha e),by simp [twoIsogeny,xn,ix,iy]⟩

end IsogenyFiber
#print axioms IsogenyFiber.twoIsogeny_kernel
#print axioms IsogenyFiber.twoIsogeny_surjective

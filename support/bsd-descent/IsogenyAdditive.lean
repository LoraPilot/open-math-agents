import IsogenyChord
import Mathlib.Order.Filter.Cofinite

namespace IsogenyFiber
open WeierstrassCurve.Affine Filter
open scoped Classical

private theorem extend_add {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Infinite A]
    (f : A → B) (H : ∀ x, ∀ᶠ y in cofinite, f (x+y)=f x+f y) :
    ∀ x y, f (x+y)=f x+f y := by
  intro x y
  have ht := (Equiv.addLeft y).injective.tendsto_cofinite (H x)
  have h : ∀ᶠ z in cofinite, f ((x+y)+z)=f (x+y)+f z ∧
      f (y+z)=f y+f z ∧ f (x+(y+z))=f x+f (y+z) :=
    (H (x+y)).and ((H y).and ht)
  obtain ⟨z,h₁,h₂,h₃⟩ := h.exists
  apply add_right_cancel (b := f z)
  rw [← h₁,add_assoc x, h₃,h₂,add_assoc]

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem at_x (a s : K) (ha : a ≠ 0) :
    ∃ y, (curve a).Nonsingular s y := by
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (s^3+a*s) (by decide : 0<2)
  exact ⟨y,smooth a ha ((on_curve _ _ _).mpr e)⟩

private theorem avoid_x (a s : K) (ha : a ≠ 0) :
    ∀ᶠ Q : (curve a).Point in cofinite, Q.xRep ≠ ![s,1] := by
  obtain ⟨y,h⟩ := at_x a s ha
  let P := Point.some s y h
  filter_upwards [eventually_cofinite_ne P,eventually_cofinite_ne (-P)] with Q n m
  intro eq
  exact (Point.eq_or_eq_neg_of_xRep_eq_xRep (Q := P) eq).elim n m

private theorem add_kernel (a s t : K) (ha : a ≠ 0) (hs : s ≠ 0)
    (Q : (curve a).Nonsingular s t) :
    twoIsogeny a ha (kernelPoint a ha + .some s t Q) = twoIsogeny a ha (.some s t Q) := by
  have e := (on_curve _ _ _).mp Q.1
  let l := t/s
  have eq : (curve a).slope s 0 t 0=l := by simp [l,hs]
  have ox : (curve a).addX s 0 l=a/s := by
    simp [curve,l]; field_simp [hs]; linear_combination e
  have oy : (curve a).addY s 0 t l= -a*t/s^2 := by
    simp [addY,negAddY,curve,l]; field_simp [hs]; linear_combination -t*e
  rw [add_comm,kernelPoint,Point.add_of_X_ne hs]
  simp only [twoIsogeny,eq,ox,oy,dif_neg hs,dif_neg (div_ne_zero ha hs),Point.some.injEq]
  constructor <;> simp only [imageX,imageY] <;> field_simp [ha,hs] <;> ring

noncomputable def twoIsogenyHom (a : K) (ha : a ≠ 0) :
    (curve a).Point →+ (curve (-4*a)).Point where
  toFun := twoIsogeny a ha
  map_zero' := rfl
  map_add' := by
    have : Infinite (curve a).Point := Infinite.of_surjective (fun P : (curve a).Point => P.xRep 0)
      (fun s => by obtain ⟨y,h⟩ := at_x a s ha; exact ⟨Point.some s y h,rfl⟩)
    apply extend_add
    intro P
    cases P with
    | zero => exact Eventually.of_forall fun Q => by change twoIsogeny a ha (0+Q)=0+_; simp
    | some x y hP =>
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by simpa using (on_curve _ _ _).mp hP.1
        subst y
        filter_upwards [eventually_cofinite_ne (0 : (curve a).Point),avoid_x a 0 ha] with Q n nz
        cases Q with
        | zero => exact (n rfl).elim
        | some s t hQ =>
          have hs : s ≠ 0 := fun h => nz (by subst s; rfl)
          simpa [twoIsogeny,kernelPoint] using add_kernel a s t ha hs hQ
      · filter_upwards [eventually_cofinite_ne (0 : (curve a).Point),avoid_x a 0 ha,
          avoid_x a x ha,avoid_x a (a/x) ha] with Q n nz neq exc
        cases Q with
        | zero => exact (n rfl).elim
        | some s t hQ =>
          have hs : s ≠ 0 := fun h => nz (by subst s; rfl)
          have ne : x ≠ s := fun h => neq (by subst s; rfl)
          have im : imageX a x ≠ imageX a s := by
            intro H
            unfold imageX at H
            field_simp [hx,hs] at H
            have fac : (x-s)*(x*s-a)=0 := by linear_combination H
            have he := (mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr ne)
            have eq : s=a/x := by field_simp [hx]; linear_combination he
            exact exc (by rw [← eq]; rfl)
          exact add_secant a x y s t ha hx hs ne im hP hQ

end IsogenyFiber
#print axioms IsogenyFiber.twoIsogenyHom

import GeneralIsogenyChord
import IsogenyAdditive

namespace DyadicDescent
open WeierstrassCurve.Affine Filter
open scoped Classical
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem at_x (a b s : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∃ y, (descentModel a b).Nonsingular s y := by
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq (s^3+a*s^2+b*s) (by decide : 0<2)
  exact ⟨y,model_smooth a b hb hd e⟩

private theorem avoid_x (a b s : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∀ᶠ Q : (descentModel a b).Point in cofinite, Q.xRep ≠ ![s,1] := by
  obtain ⟨y,h⟩ := at_x a b s hb hd
  let P := Point.some s y h
  filter_upwards [eventually_cofinite_ne P,eventually_cofinite_ne (-P)] with Q n m
  intro eq
  exact (Point.eq_or_eq_neg_of_xRep_eq_xRep (Q := P) eq).elim n m

noncomputable def descentIsogenyHom (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (descentModel a b).Point →+ (descentModel (-2*a) (a^2-4*b)).Point where
  toFun := descentIsogeny a b hb hd
  map_zero' := rfl
  map_add' := by
    have : Infinite (descentModel a b).Point := Infinite.of_surjective (fun P : (descentModel a b).Point => P.xRep 0)
      (fun s => by obtain ⟨y,h⟩ := at_x a b s hb hd; exact ⟨Point.some s y h,rfl⟩)
    apply IsogenyFiber.extend_add
    intro P
    cases P with
    | zero => exact Eventually.of_forall fun Q => by change descentIsogeny a b hb hd (0+Q)=0+_; simp
    | some x y hP =>
      by_cases hx : x=0
      · subst x
        have hy : y=0 := by simpa using (model_eq ..).mp hP.1
        subst y
        filter_upwards [eventually_cofinite_ne (0 : (descentModel a b).Point),avoid_x a b 0 hb hd] with Q n nz
        cases Q with
        | zero => exact (n rfl).elim
        | some s t hQ =>
          have hs : s ≠ 0 := fun h => nz (by subst s; rfl)
          rw [add_comm (Point.some 0 0 hP)]
          simpa [descentIsogeny] using descentIsogeny_translate a b s t hb hd hs hQ
      · filter_upwards [eventually_cofinite_ne (0 : (descentModel a b).Point),avoid_x a b 0 hb hd,
          avoid_x a b x hb hd,avoid_x a b (b/x) hb hd] with Q n nz neq exc
        cases Q with
        | zero => exact (n rfl).elim
        | some s t hQ =>
          have hs : s ≠ 0 := fun h => nz (by subst s; rfl)
          have ne : x ≠ s := fun h => neq (by subst s; rfl)
          have im : (y/x)^2 ≠ (t/s)^2 := by
            intro H
            have e1 := (model_eq ..).mp hP.1
            have e2 := (model_eq ..).mp hQ.1
            field_simp [hx,hs] at H
            have fac : (x-s)*(x*s-b)=0 := by grind
            have he := (mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr ne)
            have eq : s=b/x := by field_simp [hx]; linear_combination he
            exact exc (by rw [← eq]; rfl)
          exact descentIsogeny_add_secant a b x y s t hb hd hx hs ne im hP hQ

theorem descentIsogeny_surjective (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Function.Surjective (descentIsogenyHom a b hb hd) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some X Y h =>
    have eq := (model_eq ..).mp h.1
    by_cases hx : X=0
    · subst X
      have hy : Y=0 := by simpa using eq
      subst Y
      obtain ⟨x,hn,e⟩ := (general_two_isogeny_zero_fiber a b hb).mpr
        (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0<2))
      refine ⟨.some x 0 (model_smooth a b hb hd (by simpa using e.symm)),?_⟩
      change descentIsogeny a b hb hd (.some x 0 (model_smooth a b hb hd (by simpa using e.symm))) = _
      simp [descentIsogeny,hn]
    · have target : Y^2=X^3-2*a*X^2+(a^2-4*b)*X := by linear_combination eq
      obtain ⟨x,y,hn,e,ix,iy⟩ := (general_two_isogeny_fiber a b X Y hb hx target).mpr
        (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0<2))
      refine ⟨.some x y (model_smooth a b hb hd e),?_⟩
      change descentIsogeny a b hb hd (.some x y (model_smooth a b hb hd e)) = _
      simpa only [descentIsogeny,dif_neg hn,Point.some.injEq] using And.intro ix iy

end DyadicDescent
#print axioms DyadicDescent.descentIsogenyHom
#print axioms DyadicDescent.descentIsogeny_surjective

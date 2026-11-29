import IsogenyFiber
import CongruentOne

namespace IsogenyFiber
open WeierstrassCurve.Affine

-- An explicit common trivializing point for all conjugates of the square root.
theorem quartic_coboundary {L G : Type*} [Field L] [CharZero L] [DecidableEq L]
    (W : WeierstrassCurve.Affine L) (a t u v w : L) (ha : a ≠ 0) (ht : t ≠ 0)
    (hW : W = curve a) (huv : u ≠ 0 ∨ v ≠ 0)
    (H : CongruentOne.cover (-4*a) (t^2) u v w)
    (σ : G → L ≃+* L) (act : G → W.Point → W.Point)
    (zero_act : ∀ g, act g 0 = 0)
    (on_some : ∀ g x y (h : W.Nonsingular x y) (h' : W.Nonsingular (σ g x) (σ g y)),
      act g (.some x y h) = .some _ _ h')
    (fixed : ∀ g, σ g a = a ∧ σ g u = u ∧ σ g v = v ∧ σ g w = w ∧
      (σ g t = t ∨ σ g t = -t)) :
    ∃ hT : W.Nonsingular 0 0, ∃ P : W.Point, ∀ g,
      act g P - P = if σ g t = t then 0 else .some 0 0 hT := by
  subst W
  let hT := smooth a ha ((on_curve a 0 0).mpr (by ring))
  refine ⟨hT,?_⟩
  unfold CongruentOne.cover at H
  by_cases hv : v = 0
  · subst v
    have hu := huv.resolve_right (by simp)
    have eq : (w-t*u^2)*(w+t*u^2)=0 := by
      apply (mul_eq_zero.mp (show t^2*((w-t*u^2)*(w+t*u^2))=0 by
        linear_combination H)).resolve_left (pow_ne_zero _ ht)
    have root : w=t*u^2 ∨ w= -t*u^2 := by
      rcases mul_eq_zero.mp eq with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linear_combination h)
    refine ⟨0,fun g => ?_⟩
    obtain ⟨_,su,_,sw,_⟩ := fixed g
    have st : σ g t=t := by
      rcases root with h|h <;> have hh := congrArg (σ g) h <;>
        rw [sw] at hh <;> simp only [map_mul,map_neg,map_pow,su] at hh <;> rw [h] at hh <;>
        apply mul_right_cancel₀ (pow_ne_zero 2 hu) <;> first | linear_combination -hh | linear_combination hh
    simp [st,zero_act]
  let m := t*u/v
  let x := (m^2+t*w/v^2)/2
  let z := (m^2-t*w/v^2)/2
  have sum : x+z=m^2 := by dsimp [x,z]; ring
  have prod : x*z=a := by
    dsimp [x,z,m]
    field_simp [hv]
    linear_combination -H
  have hx : x ≠ 0 := fun h => ha (by rw [← prod,h,zero_mul])
  have eq : (curve a).Equation x (m*x) := by
    rw [on_curve,← prod]; linear_combination -x^2*sum
  let hP := smooth a ha eq
  refine ⟨.some x (m*x) hP,fun g => ?_⟩
  obtain ⟨sa,su,sv,sw,st⟩ := fixed g
  have eq' : (curve a).Equation (σ g x) (σ g (m*x)) := by
    rw [on_curve] at eq ⊢; simpa [sa] using congrArg (σ g) eq
  rw [on_some _ _ _ _ (smooth a ha eq')]
  rcases st with st|st
  · have sm : σ g m=m := by simp [m,st,su,sv]
    have sx : σ g x=x := by simp [x,sm,sw,sv,st,map_ofNat]
    simp [st,sm,sx]
  · have ne : σ g t ≠ t := by rw [st]; exact neg_ne_self.mpr ht
    have sm : σ g m= -m := by simp [m,st,su,sv,neg_div]
    have sx : σ g x=z := by simp [x,z,sm,sw,sv,st,map_ofNat,sub_eq_add_neg,neg_div]
    rw [if_neg ne]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,Point.add_of_X_ne hx]
    congr 1
    · simp [sx,curve,hx]; linear_combination sum
    · simp [sm,sx,WeierstrassCurve.Affine.addY,curve,hx]
      linear_combination -m*sum

end IsogenyFiber
#print axioms IsogenyFiber.quartic_coboundary

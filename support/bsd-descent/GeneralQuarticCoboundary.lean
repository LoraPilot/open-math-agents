import GeneralQuarticDescent

namespace DyadicDescent
open WeierstrassCurve.Affine

-- An explicit common trivializing point for all conjugates of the square root.
theorem general_quartic_coboundary {L G : Type*} [Field L] [CharZero L] [DecidableEq L]
    (W : WeierstrassCurve.Affine L) (a b t u v w : L) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (ht : t ≠ 0)
    (hW : W = descentModel a b) (huv : u ≠ 0 ∨ v ≠ 0)
    (H : t^2*w^2=(t^2)^2*u^4-2*a*t^2*u^2*v^2+(a^2-4*b)*v^4)
    (σ : G → L ≃+* L) (act : G → W.Point → W.Point)
    (zero_act : ∀ g, act g 0 = 0)
    (on_some : ∀ g x y (h : W.Nonsingular x y) (h' : W.Nonsingular (σ g x) (σ g y)),
      act g (.some x y h) = .some _ _ h')
    (fixed : ∀ g, σ g a = a ∧ σ g b = b ∧ σ g u = u ∧ σ g v = v ∧ σ g w = w ∧
      (σ g t = t ∨ σ g t = -t)) :
    ∃ hT : W.Nonsingular 0 0, ∃ P : W.Point, ∀ g,
      act g P - P = if σ g t = t then 0 else .some 0 0 hT := by
  subst W
  let hT := model_smooth a b hb hd (x := 0) (y := 0) (by ring)
  refine ⟨hT,?_⟩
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
    obtain ⟨_,_,su,_,sw,_⟩ := fixed g
    have st : σ g t=t := by
      rcases root with h|h <;> have hh := congrArg (σ g) h <;>
        rw [sw] at hh <;> simp only [map_mul,map_neg,map_pow,su] at hh <;> rw [h] at hh <;>
        apply mul_right_cancel₀ (pow_ne_zero 2 hu) <;> first | linear_combination -hh | linear_combination hh
    simp [st,zero_act]
  let m := t*u/v
  let x := (m^2-a+t*w/v^2)/2
  let z := (m^2-a-t*w/v^2)/2
  have sum : x+z=m^2-a := by dsimp [x,z]; ring
  have prod : x*z=b := by
    dsimp [x,z,m]
    field_simp [hv]
    grind
  have hx : x ≠ 0 := fun h => hb (by rw [← prod,h,zero_mul])
  have eq : (descentModel a b).Equation x (m*x) := by
    rw [model_eq,← prod]; linear_combination -x^2*sum
  let hP := model_smooth a b hb hd ((model_eq ..).mp eq)
  refine ⟨.some x (m*x) hP,fun g => ?_⟩
  obtain ⟨sa,sb,su,sv,sw,st⟩ := fixed g
  have eq' : (descentModel a b).Equation (σ g x) (σ g (m*x)) := by
    rw [model_eq] at eq ⊢; simpa [sa,sb] using congrArg (σ g) eq
  rw [on_some _ _ _ _ (model_smooth a b hb hd ((model_eq ..).mp eq'))]
  rcases st with st|st
  · have sm : σ g m=m := by simp [m,st,su,sv]
    have sx : σ g x=x := by simp [x,sa,sm,sw,sv,st,map_ofNat]
    simp [st,sm,sx]
  · have ne : σ g t ≠ t := by rw [st]; exact neg_ne_self.mpr ht
    have sm : σ g m= -m := by simp [m,st,su,sv,neg_div]
    have sx : σ g x=z := by simp [x,z,sa,sm,sw,sv,st,map_ofNat,sub_eq_add_neg,neg_div]
    rw [if_neg ne]
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm (Point.some 0 0 hT),Point.add_of_X_ne hx]
    congr 1
    · simp [sx,descentModel,hx]; linear_combination sum
    · simp [sm,sx,WeierstrassCurve.Affine.addY,descentModel,hx]
      linear_combination -m*sum

end DyadicDescent
#print axioms DyadicDescent.general_quartic_coboundary

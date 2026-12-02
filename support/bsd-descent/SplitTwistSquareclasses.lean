import TorsionTwistTranslation

/-! Local and global split-twist tests descend to the same pair of squareclass quotients. -/
namespace DyadicDescent

private theorem scale_twist {K V : Type} [Field K] [Field V] [Algebra K V] (a B r d c h : K)
    (nc : c ≠ 0) (nh : h ≠ 0) (sol : SolubleSplitTwist V a B r d) :
    SolubleSplitTwist V a B (r*c^2) (d*h^2) := by
  let j := algebraMap K V
  have C := (map_ne_zero j).mpr nc
  have H := (map_ne_zero j).mpr nh
  obtain ⟨u,v,x,y,uv,one,two⟩ := sol
  refine ⟨u/j c,v,x/j h,y/(j c*j h),uv.imp_left (fun n => div_ne_zero n C),?_,?_⟩
  · simp only [map_mul,map_pow,div_pow]
    change (j r*j c^2)*(u^2/j c^2)-_=(j d*j h^2)*(x^2/j h^2)
    simpa [C,H] using (show (j r*j c^2)*(u^2/j c^2)-_=(j d*j h^2)*(x^2/j h^2) by
      convert one using 1 <;> field_simp [C,H] <;> ring)
  · simp only [map_mul,map_pow,div_pow,mul_pow]
    convert two using 1 <;> field_simp [C,H] <;> ring

abbrev SplitLabelClass (K : Type) [Field K] := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

theorem split_twist_of_equal_classes {K V : Type} [Field K] [Field V] [Algebra K V] (a B : K)
    (r d R D : Kˣ) (hr : (QuotientGroup.mk R : SplitLabelClass K) = QuotientGroup.mk r)
    (hd : (QuotientGroup.mk D : SplitLabelClass K) = QuotientGroup.mk d) :
    SolubleSplitTwist V a B r d → SolubleSplitTwist V a B R D := by
  obtain ⟨c,hc⟩ := QuotientGroup.eq_iff_div_mem.mp hr
  obtain ⟨h,hh⟩ := QuotientGroup.eq_iff_div_mem.mp hd
  have factor (U u k : Kˣ) (eq : (powMonoidHom 2 : Kˣ →* Kˣ) k = U/u) :
      (U : K) = (u : K)*(k : K)^2 := by
    have H := congrArg Units.val eq
    change ((k^2 : Kˣ) : K) = ((U/u : Kˣ) : K) at H
    rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val] at H
    rw [(div_eq_iff u.ne_zero).mp H.symm,mul_comm]
  intro sol
  rw [factor R r c hc,factor D d h hh]
  exact scale_twist a B _ _ _ _ c.ne_zero h.ne_zero sol

end DyadicDescent
#print axioms DyadicDescent.split_twist_of_equal_classes

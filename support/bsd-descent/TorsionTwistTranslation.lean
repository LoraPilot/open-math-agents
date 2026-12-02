import LocallySolubleSplitTwist

/-! Translation at the root zero exchanges the two homogeneous coordinates
of a split descent twist, over the ground field and all its completions. -/
namespace DyadicDescent

private theorem swap_twist {F : Type*} [Field F] (e f r d : F) (ne : e ≠ 0)
    (nr : r ≠ 0) (nd : d ≠ 0)
    (sol : ∃ u v x y : F, (u ≠ 0 ∨ v ≠ 0) ∧ r*u^2-e*v^2=d*x^2 ∧ r*u^2-f*v^2=r*d*y^2) :
    ∃ U V X Y : F, (U ≠ 0 ∨ V ≠ 0) ∧
      (e*f/r)*U^2-e*V^2=(-e/d)*X^2 ∧ (e*f/r)*U^2-f*V^2=(e*f/r)*(-e/d)*Y^2 := by
  obtain ⟨u,v,x,y,uv,hx,hy⟩ := sol
  refine ⟨v,u,d*y,d*x/e,uv.symm,?_,?_⟩
  · field_simp [nr,nd]; linear_combination -hy
  · field_simp [nr,nd,ne]; linear_combination -f*hx

theorem split_twist_translate_zero {K V : Type} [Field K] [Field V] [Algebra K V]
    (a B r d : K) (nr : r ≠ 0) (nd : d ≠ 0) (ne : a+2*B ≠ 0) (nf : a-2*B ≠ 0) :
    SolubleSplitTwist V a B r d ↔
      SolubleSplitTwist V a B ((a+2*B)*(a-2*B)/r) (-(a+2*B)/d) := by
  let j := algebraMap K V
  let e := j a+2*j B
  let f := j a-2*j B
  have E : e ≠ 0 := by simpa [e,map_ofNat] using (map_ne_zero j).mpr ne
  have F : f ≠ 0 := by simpa [f,map_ofNat] using (map_ne_zero j).mpr nf
  have R := (map_ne_zero j).mpr nr
  have D := (map_ne_zero j).mpr nd
  unfold SolubleSplitTwist
  simp only [map_div₀,map_mul,map_add,map_sub,map_ofNat,map_neg]
  constructor
  · exact swap_twist e f (j r) (j d) E R D
  · intro h
    have H := swap_twist e f (e*f/j r) (-e/j d) E (div_ne_zero (mul_ne_zero E F) R)
      (div_ne_zero (neg_ne_zero.mpr E) D) h
    rwa [show e*f/(e*f/j r)=j r by field_simp [E,F,R],
      show -e/(-e/j d)=j d by field_simp [E,D]] at H

end DyadicDescent
#print axioms DyadicDescent.split_twist_translate_zero

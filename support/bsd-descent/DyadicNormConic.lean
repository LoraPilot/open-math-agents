import QuarticCongruence

/-! A dyadic norm obstruction invariant under independent square factors in
the coefficient and label, without integrality of the middle coefficient. -/
namespace DyadicDescent

theorem dyadic_five_norm_obstruction {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 8)
    (B D : R) (hd : q D = 5) (hb : q B = 2 ∨ q B = 6)
    (a s t : F) (ns : s ≠ 0) (nt : t ≠ 0) :
    ¬ LocallySolubleQuartic F a (algebraMap R F B*s^2) (algebraMap R F D*t^2) := by
  let j := algebraMap R F
  have nd : D ≠ 0 := by intro h; rw [h,map_zero] at hd; exact (by decide : (0 : ZMod 8) ≠ 5) hd
  intro sol
  obtain ⟨x,y,h⟩ := norm_of_soluble_ratio_quartic _ _ _
    (mul_ne_zero (fun h => nd (ints.hom_inj (h.trans (map_zero j).symm))) (pow_ne_zero _ nt)) sol
  change x^2-j D*t^2*y^2=j B*s^2 at h
  obtain ⟨k,_,Y,Z,hY,hZ,chart⟩ := normalize_quartic_pair ν ints (t*y) s (Or.inr ns)
  have eq : j (D*Y^2+B*Z^2) = (k*x)^2 := by
    simp only [j,map_add,map_mul,map_pow,hY,hZ]
    linear_combination -k^2*h
  have small := ints.map_le_one (D*Y^2+B*Z^2)
  change ν (j _) ≤ 1 at small
  rw [eq,map_pow] at small
  obtain ⟨X,hX⟩ := ints.exists_of_le_one (show ν (k*x) ≤ 1 by
    by_contra! big
    exact (not_lt_of_ge small) (one_lt_pow₀ big (by decide)))
  have lift : X^2 = D*Y^2+B*Z^2 := ints.hom_inj (by rw [map_pow,hX]; exact eq.symm)
  have red := congrArg q lift
  simp only [map_add,map_mul,map_pow,hd] at red
  rcases chart with c | c <;> rw [c,map_one,one_pow,mul_one] at red
  · rcases hb with b | b <;> rw [b] at red
    · exact (by decide : ∀ x z : ZMod 8, x^2 ≠ 5+2*z^2) _ _ red
    · exact (by decide : ∀ x z : ZMod 8, x^2 ≠ 5+6*z^2) _ _ red
  · rcases hb with b | b <;> rw [b] at red
    · exact (by decide : ∀ x y : ZMod 8, x^2 ≠ 5*y^2+2) _ _ red
    · exact (by decide : ∀ x y : ZMod 8, x^2 ≠ 5*y^2+6) _ _ red

end DyadicDescent
#print axioms DyadicDescent.dyadic_five_norm_obstruction

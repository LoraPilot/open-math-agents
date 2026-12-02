import QuarticCongruence

/-! A dyadic norm obstruction invariant under independent square factors in
the coefficient and label, without integrality of the middle coefficient. -/
namespace DyadicDescent

theorem quartic_primitive_norm_conic {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (B D : R) (nd : D ≠ 0)
    (a s t : F) (ns : s ≠ 0) (nt : t ≠ 0)
    (sol : LocallySolubleQuartic F a (algebraMap R F B*s^2) (algebraMap R F D*t^2)) :
    ∃ X Y Z : R, (Y=1 ∨ Z=1) ∧ X^2=D*Y^2+B*Z^2 := by
  let j := algebraMap R F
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
  exact ⟨X,Y,Z,chart,lift⟩

theorem dyadic_five_norm_obstruction {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 8)
    (B D : R) (hd : q D = 5) (hb : q B = 2 ∨ q B = 6)
    (a s t : F) (ns : s ≠ 0) (nt : t ≠ 0) :
    ¬ LocallySolubleQuartic F a (algebraMap R F B*s^2) (algebraMap R F D*t^2) := by
  have nd : D ≠ 0 := by intro h; rw [h,map_zero] at hd; exact (by decide : (0 : ZMod 8) ≠ 5) hd
  intro sol
  obtain ⟨X,Y,Z,chart,lift⟩ := quartic_primitive_norm_conic ν ints B D nd a s t ns nt sol
  have red := congrArg q lift
  simp only [map_add,map_mul,map_pow,hd] at red
  rcases chart with c | c <;> rw [c,map_one,one_pow,mul_one] at red
  · rcases hb with b | b <;> rw [b] at red
    · exact (by decide : ∀ x z : ZMod 8, x^2 ≠ 5+2*z^2) _ _ red
    · exact (by decide : ∀ x z : ZMod 8, x^2 ≠ 5+6*z^2) _ _ red
  · rcases hb with b | b <;> rw [b] at red
    · exact (by decide : ∀ x y : ZMod 8, x^2 ≠ 5*y^2+2) _ _ red
    · exact (by decide : ∀ x y : ZMod 8, x^2 ≠ 5*y^2+6) _ _ red

/-- The full mod-16 norm test only requires four possible squares per chart. -/
theorem quartic_norm_mod_sixteen {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 16)
    (B D : R) (nd : D ≠ 0) (a s t : F) (ns : s ≠ 0) (nt : t ≠ 0)
    (sol : LocallySolubleQuartic F a (algebraMap R F B*s^2) (algebraMap R F D*t^2)) :
    let squares : Finset (ZMod 16) := {0,1,4,9}
    ∃ c ∈ squares, q D+q B*c ∈ squares ∨ q D*c+q B ∈ squares := by
  intro squares
  have sq : ∀ u : ZMod 16, u^2 ∈ squares := by decide
  obtain ⟨X,Y,Z,chart,lift⟩ := quartic_primitive_norm_conic ν ints B D nd a s t ns nt sol
  have red := congrArg q lift
  simp only [map_add,map_mul,map_pow] at red
  rcases chart with h | h <;> rw [h,map_one,one_pow,mul_one] at red
  · exact ⟨_,sq (q Z),Or.inl (red ▸ sq (q X))⟩
  · exact ⟨_,sq (q Y),Or.inr (red ▸ sq (q X))⟩

end DyadicDescent
#print axioms DyadicDescent.dyadic_five_norm_obstruction
#print axioms DyadicDescent.quartic_norm_mod_sixteen

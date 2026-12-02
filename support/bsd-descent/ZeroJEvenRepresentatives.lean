import ZeroJOddSmoothSha

/-! The remaining minus-two quartic for the four even squarefree twist
parameters supported on two and three. -/
namespace DyadicDescent

private theorem missing_even_point (h : ℤ) (hh : h = 1 ∨ h = -3) :
    ¬ LocallySolubleQuartic ℚ_[2] (3*(2*(h:ℚ))) (3*(2*(h:ℚ))^2) (-2) := by
  rintro ⟨u,v,w,n,eq⟩
  let ν := NormedField.valuation (K := ℚ_[2])
  have ints : ν.Integers ℤ_[2] :=
    ⟨Subtype.coe_injective, fun z => z.property, fun z hz => ⟨⟨z,hz⟩,rfl⟩⟩
  obtain ⟨t,_,U,V,hU,hV,chart⟩ := normalize_quartic_pair ν ints u v n
  let P : ℤ_[2] := -2*U^4-12*h*U^2*V^2+6*h^2*V^4
  let j := algebraMap ℤ_[2] ℚ_[2]
  have lift : j P = (t^2*w)^2 := by
    unfold P j
    simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow,map_intCast,hU,hV]
    simp only [map_mul,map_intCast,map_ofNat,map_pow,map_neg] at eq
    linear_combination t^4/2*eq
  have bound := ints.map_le_one P
  change ν (j P) ≤ 1 at bound
  rw [lift,map_pow] at bound
  obtain ⟨W,hW⟩ := ints.exists_of_le_one (show ν (t^2*w) ≤ 1 by
    by_contra! big
    exact (one_lt_pow₀ big (by decide : (2:ℕ) ≠ 0)).not_ge bound)
  have integral : W^2=P := ints.hom_inj (by rw [map_pow,hW]; exact lift.symm)
  let q : ℤ_[2] →+* ZMod 16 := PadicInt.toZModPow 4
  have red := congrArg q integral
  simp only [P,map_sub,map_add,map_mul,map_neg,map_ofNat,map_pow,map_intCast] at red
  rcases chart with rfl | rfl <;> rw [map_one] at red
  all_goals rcases hh with rfl | rfl <;> norm_num at red
  all_goals revert red; generalize q W = z; first | generalize q U = x | generalize q V = x
  all_goals first | revert z x; decide | revert z; generalize q V = x; revert x; decide

theorem zero_j_even_representatives_sha_two (c : ℤ)
    (hc : c = 2 ∨ c = -2 ∨ c = 6 ∨ c = -6)
    (S : (descentModel (3*(c:ℚ)) (3*(c:ℚ)^2)).tateShafarevich) (two : 2 • S = 0) : S = 0 := by
  apply zero_j_smooth_sha_two c _ 1 _ _ S two
  · rcases hc with rfl | rfl | rfl | rfl <;> decide
  · rcases hc with rfl | rfl | rfl | rfl <;> decide
  · intro point
    rcases hc with rfl | rfl | rfl | rfl
    · exact (missing_even_point 1 (Or.inl rfl) (by convert point using 1 <;> norm_num)).elim
    · exact ⟨1,1,4,Or.inl one_ne_zero,by norm_num⟩
    · exact ⟨1,1,4,Or.inl one_ne_zero,by norm_num⟩
    · exact (missing_even_point (-3) (Or.inr rfl) (by convert point using 1 <;> norm_num)).elim

end DyadicDescent
#print axioms DyadicDescent.zero_j_even_representatives_sha_two

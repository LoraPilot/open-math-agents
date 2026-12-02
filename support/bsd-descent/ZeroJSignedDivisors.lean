import ZeroJTwoAdic
import DyadicNormConic

/-! Real and dyadic solubility determine the signed divisor labels of six
for the second zero-j quartic, for every nonzero rational twist parameter. -/
namespace DyadicDescent

theorem zero_j_signed_divisor_test (c t : ℚ) (hc : c ≠ 0) (ht : t ≠ 0)
    (d : ℤ) (hd : d ∣ 6)
    (realPoint : LocallySolubleQuartic ℝ (-6*c) (-3*c^2) ((d:ℚ)*t^2))
    (twoPoint : LocallySolubleQuartic ℚ_[2] (-6*c) (-3*c^2) ((d:ℚ)*t^2)) :
    (d = 1 ∨ d = 3) ∧ LocallySolubleQuartic ℚ (-6*c) (-3*c^2) ((d:ℚ)*t^2) := by
  have nd : d ≠ 0 := by rintro rfl; norm_num at hd
  have nr : (d:ℚ)*t^2 ≠ 0 := mul_ne_zero (by exact_mod_cast nd) (pow_ne_zero _ ht)
  obtain ⟨x,y,h⟩ := norm_of_soluble_ratio_quartic _ _ _ nr realPoint
  norm_num at h
  have pos : 0 < d := by
    by_contra! neg
    have nonpos : (d:ℝ)*(t:ℝ)^2*y^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg)
        (sq_nonneg _)) (sq_nonneg _)
    have nc : (c:ℝ) ≠ 0 := by exact_mod_cast hc
    nlinarith [sq_nonneg x,sq_pos_of_ne_zero nc]
  let ν := NormedField.valuation (K := ℚ_[2])
  have ints : ν.Integers ℤ_[2] :=
    ⟨Subtype.coe_injective, fun z => z.property, fun z hz => ⟨⟨z,hz⟩,rfl⟩⟩
  let j := algebraMap ℚ ℚ_[2]
  have sol : LocallySolubleQuartic ℚ_[2] (-6*j c)
      (algebraMap ℤ_[2] ℚ_[2] (-3)*(j c)^2)
      (algebraMap ℤ_[2] ℚ_[2] (d:ℤ_[2])*(j t)^2) := by
    simpa only [LocallySolubleQuartic,j,map_mul,map_neg,map_ofNat,map_pow,map_intCast,
      Algebra.algebraMap_self,RingHom.id_apply] using twoPoint
  obtain ⟨X,Y,Z,chart,eq⟩ := quartic_primitive_norm_conic ν ints (-3) (d:ℤ_[2])
    (by exact_mod_cast nd) _ _ _ ((map_ne_zero j).mpr hc) ((map_ne_zero j).mpr ht) sol
  let q : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have red := congrArg q eq
  simp only [map_add,map_mul,map_pow,map_neg,map_ofNat,map_intCast] at red
  have bound : d ≤ 6 := Int.le_of_dvd (by decide) hd
  have good : d = 1 ∨ d = 3 := by
    have test : ∀ D x y z : ZMod 8, (D=2 ∨ D=6) → (y=1 ∨ z=1) →
        x^2 ≠ D*y^2 + -3*z^2 := by decide
    have bad : ¬ ((d:ZMod 8)=2 ∨ (d:ZMod 8)=6) := fun H =>
      test _ _ _ _ H (chart.imp (fun e => by rw [e,map_one]) (fun e => by rw [e,map_one])) red
    interval_cases d <;> norm_num at *
  refine ⟨good,?_⟩
  rcases good with rfl | rfl
  · exact ⟨1,0,t,Or.inl one_ne_zero,by simp; ring⟩
  · refine ⟨0,1,4*c/t,Or.inr one_ne_zero,?_⟩
    simp only [Algebra.algebraMap_self,RingHom.id_apply]
    push_cast
    field_simp
    ring

end DyadicDescent
#print axioms DyadicDescent.zero_j_signed_divisor_test

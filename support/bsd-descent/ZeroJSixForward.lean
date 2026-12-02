import ZeroJSixDualSupport

/-! Local-to-global solubility for the forward quartic at parameter six. -/
namespace DyadicDescent

theorem zero_j_six_forward_global (d : ℤ) (nd : d ≠ 0) (sf : Squarefree d.natAbs)
    (finitePoint : ∀ (p : ℕ) [Fact p.Prime],
      LocallySolubleQuartic ℚ_[p] (18:ℚ) 108 (d:ℚ)) :
    LocallySolubleQuartic ℚ (18:ℚ) 108 (d:ℚ) := by
  have support := squarefree_quartic_support_six (-36) (-108) d nd sf (by
    intro p hp h
    have pos : (p:ℤ) ∣ 108 := by simpa using h
    exact hp.dvd_of_dvd_pow (dvd_trans (by exact_mod_cast pos : p ∣ 108) (by decide : 108 ∣ 6^3))) (by
    intro p _
    obtain ⟨u,v,w,h,eq⟩ := finitePoint p
    norm_num at eq
    exact ⟨u,v,w,h,by push_cast; linear_combination eq⟩)
  let ν := NormedField.valuation (K := ℚ_[2])
  have ints : ν.Integers ℤ_[2] :=
    ⟨Subtype.coe_injective, fun z => z.property, fun z hz => ⟨⟨z,hz⟩,rfl⟩⟩
  have sol : LocallySolubleQuartic ℚ_[2] (18:ℚ_[2])
      (algebraMap ℤ_[2] ℚ_[2] 3*6^2) (algebraMap ℤ_[2] ℚ_[2] (d:ℤ_[2])*1^2) := by
    rw [map_ofNat, map_intCast, one_pow, mul_one, show (3:ℚ_[2])*6^2=108 by norm_num]
    simpa only [LocallySolubleQuartic,Algebra.algebraMap_self,RingHom.id_apply,map_ofNat,map_intCast] using finitePoint 2
  obtain ⟨X,Y,Z,chart,eq⟩ := quartic_primitive_norm_conic ν ints 3 (d:ℤ_[2])
    (by exact_mod_cast nd) _ 6 1 (by norm_num) one_ne_zero sol
  let q : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have red := congrArg q eq
  simp only [map_add,map_mul,map_pow,map_ofNat,map_intCast] at red
  have allowed := (by decide : ∀ D x y z : ZMod 8, (y=1 ∨ z=1) →
    x^2=D*y^2+3*z^2 → D ∈ ({0,1,4,5,6} : Finset (ZMod 8))) _ _ _ _
    (chart.imp (fun e => by rw [e,map_one]) (fun e => by rw [e,map_one])) red
  have bound := Nat.le_of_dvd (by decide : 0 < 6) support
  have sign := Int.natAbs_eq d
  have lo : -6 ≤ d := by omega
  have hi : d ≤ 6 := by omega
  have cases : d = 1 ∨ d = -3 ∨ d = -2 ∨ d = 6 := by
    interval_cases d <;> norm_num at * <;> revert allowed <;> decide
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨1,0,1,Or.inl one_ne_zero,by norm_num⟩
  · exact ⟨0,1,6,Or.inr one_ne_zero,by norm_num⟩
  · exact ⟨1,1,4,Or.inl one_ne_zero,by norm_num⟩
  · exact ⟨3,1,12,Or.inr one_ne_zero,by norm_num⟩

end DyadicDescent
#print axioms DyadicDescent.zero_j_six_forward_global

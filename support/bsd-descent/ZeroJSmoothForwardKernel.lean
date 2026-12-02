import ZeroJSmoothDualKernel

/-! A single quartic local-to-global test controls the forward kernel for
integral zero-j twist parameters supported on two and three. -/
namespace DyadicDescent

theorem zero_j_smooth_forward_kernel (c : ℤ) (nc : c ≠ 0) (k : ℕ) (smooth : c ∣ 6^k)
    (test : LocallySolubleQuartic ℚ_[2] (3*(c:ℚ)) (3*(c:ℚ)^2) (-2) →
      LocallySolubleQuartic ℚ (3*(c:ℚ)) (3*(c:ℚ)^2) (-2))
    (hb : 3*(c:ℚ)^2 ≠ 0) (hd : (3*(c:ℚ))^2-4*(3*(c:ℚ)^2) ≠ 0)
    (S : (descentModel (3*(c:ℚ)) (3*(c:ℚ)^2)).tateShafarevich)
    (kill : descentShaHom _ _ hb hd S = 0) : S = 0 := by
  apply kernel_zero_of_squarefree_test _ _ hb hd _ S kill
  intro d nd sf _ finitePoint
  have support := squarefree_quartic_support_six (-6*c) (-3*c^2) d nd sf (by
    intro p hp h
    have prime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases prime.dvd_mul.mp h with h | h
    · have h3 : (p:ℤ) ∣ 3 := by simpa using h
      exact dvd_trans (by exact_mod_cast h3 : p ∣ 3) (by decide)
    · exact_mod_cast prime.dvd_of_dvd_pow (dvd_trans (prime.dvd_of_dvd_pow h) smooth)) (by
    intro p _
    obtain ⟨u,v,w,h,eq⟩ := finitePoint p
    refine ⟨u,v,w,h,?_⟩
    simp only [map_mul,map_intCast,map_ofNat,map_pow,Int.cast_mul,Int.cast_pow] at eq ⊢
    linear_combination eq)
  let ν := NormedField.valuation (K := ℚ_[2])
  have ints : ν.Integers ℤ_[2] :=
    ⟨Subtype.coe_injective, fun z => z.property, fun z hz => ⟨⟨z,hz⟩,rfl⟩⟩
  have sol : LocallySolubleQuartic ℚ_[2] (3*(c:ℚ_[2]))
      (algebraMap ℤ_[2] ℚ_[2] 3*(c:ℚ_[2])^2) (algebraMap ℤ_[2] ℚ_[2] (d:ℤ_[2])*1^2) := by
    rw [map_ofNat, map_intCast, one_pow, mul_one]
    simpa only [LocallySolubleQuartic,Algebra.algebraMap_self,RingHom.id_apply,map_ofNat,map_intCast,map_mul,map_pow] using finitePoint 2
  obtain ⟨X,Y,Z,chart,eq⟩ := quartic_primitive_norm_conic ν ints 3 (d:ℤ_[2])
    (by exact_mod_cast nd) _ (c:ℚ_[2]) 1 (by exact_mod_cast nc) one_ne_zero sol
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
  have alt (V : Type) [Field V] [Algebra ℚ V] :
      LocallySolubleQuartic V (3*(c:ℚ)) (3*(c:ℚ)^2) 6 ↔
      LocallySolubleQuartic V (3*(c:ℚ)) (3*(c:ℚ)^2) (-2) := by
    have swap := locallySolubleQuartic_complement (V := V) _ _ (6:ℚ) (by norm_num) hd
    rw [show ((3*(c:ℚ))^2-4*(3*(c:ℚ)^2))/6 = -2*((c:ℚ)/2)^2 by ring] at swap
    exact swap.trans (locallySolubleQuartic_mul_square _ _ _ _ (div_ne_zero (by exact_mod_cast nc) (by norm_num)))
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨1,0,1,Or.inl one_ne_zero,by simp⟩
  · exact ⟨0,1,(c:ℚ),Or.inr one_ne_zero,by simp; ring⟩
  · exact test (finitePoint 2)
  · exact (alt ℚ).mpr (test ((alt ℚ_[2]).mp (finitePoint 2)))

theorem zero_j_smooth_sha_two (c : ℤ) (nc : c ≠ 0) (k : ℕ) (smooth : c ∣ 6^k)
    (test : LocallySolubleQuartic ℚ_[2] (3*(c:ℚ)) (3*(c:ℚ)^2) (-2) →
      LocallySolubleQuartic ℚ (3*(c:ℚ)) (3*(c:ℚ)^2) (-2))
    (S : (descentModel (3*(c:ℚ)) (3*(c:ℚ)^2)).tateShafarevich) (two : 2 • S = 0) :
    S = 0 := by
  let a := 3*(c:ℚ)
  let b := 3*(c:ℚ)^2
  have n : (c:ℚ) ≠ 0 := by exact_mod_cast nc
  have hb : b ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ n)
  have discr : a^2-4*b = -3*(c:ℚ)^2 := by dsimp [a,b]; ring
  have hd : a^2-4*b ≠ 0 := discr ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ n)
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  let f := descentShaHom a b hb hd
  have mem : f S ∈ (descentDualShaHom a b hb hd).ker :=
    (descent_dual_after_forward a b hb hd S).trans two
  rw [dual_sha_kernel_eq_second a b hb hd hd'] at mem
  have second (A B : ℚ) (ha : A = -6*(c:ℚ)) (hB : B = -3*(c:ℚ)^2)
      (h : B ≠ 0) (h' : A^2-4*B ≠ 0) (x : (descentModel A B).tateShafarevich)
      (kill : descentShaHom A B h h' x = 0) : x = 0 := by
    subst A; subst B
    exact zero_j_smooth_second_kernel c nc k smooth h h' x kill
  have zero := second (-2*a) (a^2-4*b) (by dsimp [a]; ring) discr hd hd' (f S) mem
  exact zero_j_smooth_forward_kernel c nc k smooth test hb hd S zero

end DyadicDescent
#print axioms DyadicDescent.zero_j_smooth_forward_kernel
#print axioms DyadicDescent.zero_j_smooth_sha_two

import ZeroJDualFive

/-! The dual dyadic obstruction on squareclasses of twists and on both
complementary labels. -/
namespace DyadicDescent

theorem zero_j_dual_excluded_squareclasses {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 512)
    (c r : R) (unit : IsUnit r) (hc : q c = 6) (hr : q r = 5)
    (s t : F) (ns : s ≠ 0) (nt : t ≠ 0) :
    let C := algebraMap R F c*s^2
    let D := algebraMap R F r
    ∀ d ∈ ({D*t^2, 3*D*t^2} : Set F),
      ¬ LocallySolubleQuartic F (-6*C) (-3*C^2) d := by
  intro C D
  have nr : D ≠ 0 := (unit.map (algebraMap R F)).ne_zero
  have nc : c ≠ 0 := by
    intro h
    rw [h,map_zero] at hc
    exact (by decide : (0 : ZMod 512) ≠ 6) hc
  have nC : C ≠ 0 := mul_ne_zero (fun h => nc (ints.hom_inj (h.trans (map_zero _).symm))) (pow_ne_zero _ ns)
  have first (k : F) (nk : k ≠ 0) : ¬ LocallySolubleQuartic F (-6*C) (-3*C^2) (D*k^2) := by
    rintro ⟨u,v,w,nonzero,eq⟩
    apply zero_j_dual_five_exclusion ν ints q c r unit hc hr
    refine ⟨k*u,s*v,k*w,nonzero.imp (mul_ne_zero nk) (mul_ne_zero ns),?_⟩
    simp only [Algebra.algebraMap_self,RingHom.id_apply] at eq ⊢
    simp only [map_mul,map_neg,map_ofNat,map_pow]
    dsimp [C,D] at eq
    linear_combination eq
  intro d hd
  rcases hd with h | h
  · exact h ▸ first t nt
  · have e : d = 3*D*t^2 := h
    subst d
    intro sol
    have nd : 3*D*t^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) nr) (pow_ne_zero _ nt)
    have disc : (-6*C)^2-4*(-3*C^2) ≠ 0 := by
      rw [show (-6*C)^2-4*(-3*C^2) = 48*C^2 by ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ nC)
    have alt := (locallySolubleQuartic_complement (V := F) _ _ _ nd disc).mp sol
    apply first (4*C/(D*t)) (div_ne_zero (mul_ne_zero (by norm_num) nC) (mul_ne_zero nr nt))
    rwa [show D*(4*C/(D*t))^2 = ((-6*C)^2-4*(-3*C^2))/(3*D*t^2) by field_simp; ring]

end DyadicDescent
#print axioms DyadicDescent.zero_j_dual_excluded_squareclasses

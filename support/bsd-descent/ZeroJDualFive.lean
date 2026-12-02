import QuarticCongruence

/-! A primitive mod-512 obstruction for the unit label five on the
dual quartic of the zero-j twist with parameter six. -/
namespace DyadicDescent

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem zero_j_dual_five_exclusion {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 512)
    (c r : R) (unit : IsUnit r) (hc : q c = 6) (hr : q r = 5) :
    ¬ LocallySolubleQuartic F (algebraMap R F (-6*c)) (algebraMap R F (-3*c^2))
      (algebraMap R F r) := by
  intro sol
  obtain ⟨u,v,w,chart,eq⟩ := unit_quartic_congruence ν ints q _ _ _ unit sol
  simp only [map_mul,map_neg,map_ofNat,map_pow,hc,hr] at eq
  let excluded (z : ZMod 512) : Prop := z.val % 8 = 1 ∨ z = 64 ∨ z = 192 ∨ z = 496
  have lhs : ∀ w : ZMod 512, ¬ excluded (5*w^2) := by decide
  apply lhs w
  rw [eq]
  rcases chart with h | h
  · subst u
    exact (by decide : ∀ v : ZMod 512, excluded
      ((5*1^2-(-6*6)*v^2)^2-4*(-3*6^2)*v^4)) v
  · subst v
    exact (by decide : ∀ u : ZMod 512, excluded
      ((5*u^2-(-6*6)*1^2)^2-4*(-3*6^2)*1^4)) u

end DyadicDescent
#print axioms DyadicDescent.zero_j_dual_five_exclusion

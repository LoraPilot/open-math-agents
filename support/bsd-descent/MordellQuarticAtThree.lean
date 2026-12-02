import QuarticCongruence

/-! A necessary condition modulo nine for both Mordell descent quartics. -/
namespace DyadicDescent

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mordell_unit_label_at_three {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 9)
    (c r : R) (unit : IsUnit r) (hc : (q c).val % 3 ≠ 0)
    (sol : LocallySolubleQuartic F (algebraMap R F (-3*c)) (algebraMap R F (3*c^2))
        (algebraMap R F r) ∨
      LocallySolubleQuartic F (algebraMap R F (6*c)) (algebraMap R F (-3*c^2))
        (algebraMap R F r)) : (q r).val % 3 ≠ 2 := by
  intro bad
  have test : ∀ c r t w : ZMod 9, c.val % 3 ≠ 0 → r.val % 3 = 2 →
      ∀ p ∈ [(-3*c,3*c^2),(6*c,-3*c^2)], ∀ z ∈ [(1,t),(t,1)],
      r*w^2 ≠ (r*z.1^2-p.1*z.2^2)^2-4*p.2*z.2^4 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    decide +kernel
  rcases sol with sol | sol <;>
    obtain ⟨U,V,W,chart,eq⟩ := unit_quartic_congruence ν ints q _ _ _ unit sol <;>
    simp only [map_neg,map_ofNat,map_mul,map_pow] at eq <;>
    rcases chart with h | h
  · subst U
    exact test _ _ V W hc bad (-3*q c,3*(q c)^2) (by simp) (1,V) (by simp) eq
  · subst V
    exact test _ _ U W hc bad (-3*q c,3*(q c)^2) (by simp) (U,1) (by simp) eq
  · subst U
    exact test _ _ V W hc bad (6*q c,-3*(q c)^2) (by simp) (1,V) (by simp) eq
  · subst V
    exact test _ _ U W hc bad (6*q c,-3*(q c)^2) (by simp) (U,1) (by simp) eq

end DyadicDescent
#print axioms DyadicDescent.mordell_unit_label_at_three

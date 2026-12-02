import QuarticCongruence

/-! A dyadic obstruction on a family whose norm conic has an explicit point. -/
namespace DyadicDescent

theorem quartic_fails_despite_norm_point {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 16)
    (a r : R) (unit : IsUnit r) (ha : q a = 3) (hr : q r = 3) :
    (∃ x y : R, x^2-r*y^2 = 1-r) ∧
    ¬ LocallySolubleQuartic F (algebraMap R F a) (algebraMap R F (1-r)) (algebraMap R F r) := by
  refine ⟨⟨1,1,by ring⟩,?_⟩
  intro sol
  obtain ⟨U,V,W,chart,eq⟩ := unit_quartic_congruence ν ints q a (1-r) r unit sol
  rw [map_sub,map_one,ha,hr] at eq
  rcases chart with h | h
  · subst U
    exact (by decide : ∀ v w : ZMod 16,
      3*w^2 ≠ (3*1^2-3*v^2)^2-4*(1-3)*v^4) V W eq
  · subst V
    exact (by decide : ∀ u w : ZMod 16,
      3*w^2 ≠ (3*u^2-3*1^2)^2-4*(1-3)*1^4) U W eq

end DyadicDescent
#print axioms DyadicDescent.quartic_fails_despite_norm_point

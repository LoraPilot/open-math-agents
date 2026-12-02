import RamifiedNormResidue

/-! A primitive congruence test for unit labels, including at primes above two. -/
namespace DyadicDescent

theorem unit_quartic_congruence {F : Type} {Γ R S : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F] [CommRing S]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* S) (a b r : R) (unit : IsUnit r)
    (sol : LocallySolubleQuartic F (algebraMap R F a) (algebraMap R F b) (algebraMap R F r)) :
    ∃ U V W : S, (U = 1 ∨ V = 1) ∧
      q r*W^2 = (q r*U^2-q a*V^2)^2-4*q b*V^4 := by
  let j := algebraMap R F
  obtain ⟨u,v,w,n,eq⟩ := sol
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at eq
  obtain ⟨t,_,U,V,hU,hV,one⟩ := normalize_quartic_pair ν ints u v n
  let X := r*U^2-a*V^2
  have scaled : j (X^2-4*b*(V^2)^2) = j r*(t^2*w)^2 := by
    simp only [X,j,map_sub,map_pow,map_mul,map_ofNat,hU,hV]
    linear_combination -t^4*eq
  obtain ⟨W,hW⟩ := integral_conic_last_coordinate ν ints b r X (V^2) _ unit scaled
  have lift : r*W^2 = X^2-4*b*(V^2)^2 := by
    apply ints.hom_inj
    rw [map_mul,map_pow,hW]
    exact scaled.symm
  refine ⟨q U,q V,q W,?_,?_⟩
  · rcases one with h | h
    · exact Or.inl (h ▸ map_one q)
    · exact Or.inr (h ▸ map_one q)
  simpa only [X,map_mul,map_pow,map_sub,map_ofNat,←pow_mul] using congrArg q lift

/-- A dyadic obstruction visible modulo sixteen for coefficient residues (0,2,5). -/
theorem quartic_mod_sixteen_exclusion {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 16)
    (a b r : R) (unit : IsUnit r) (ha : q a = 0) (hb : q b = 2) (hr : q r = 5) :
    ¬ LocallySolubleQuartic F (algebraMap R F a) (algebraMap R F b) (algebraMap R F r) := by
  intro sol
  obtain ⟨U,V,W,chart,eq⟩ := unit_quartic_congruence ν ints q a b r unit sol
  rw [ha,hb,hr] at eq
  rcases chart with h | h
  · subst U
    exact (by decide : ∀ v w : ZMod 16, 5*w^2 ≠ (5*1^2-0*v^2)^2-4*2*v^4) V W eq
  · subst V
    exact (by decide : ∀ u w : ZMod 16, 5*w^2 ≠ (5*u^2-0*1^2)^2-4*2*1^4) U W eq

/-- The unit squareclass 5 modulo 8 is impossible when b is twice a unit.
No restriction on the integral coefficient a is required. -/
theorem quartic_five_mod_eight_exclusion {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 16)
    (a b r : R) (unit : IsUnit r) (hb : 4*q b = 8) (hr : q r = 5 ∨ q r = 13) :
    ¬ LocallySolubleQuartic F (algebraMap R F a) (algebraMap R F b) (algebraMap R F r) := by
  intro sol
  obtain ⟨U,V,W,chart,eq⟩ := unit_quartic_congruence ν ints q a b r unit sol
  rw [hb] at eq
  let X := q r*U^2-q a*V^2
  have diff : X^2-q r*W^2 = 8*V^4 := by dsimp [X]; linear_combination -eq
  have evenV : V.val % 2 = 0 := by
    rcases hr with h | h <;> rw [h] at diff
    · exact (by decide : ∀ x w v : ZMod 16, x^2-5*w^2=8*v^4 → v.val%2=0) X W V diff
    · exact (by decide : ∀ x w v : ZMod 16, x^2-13*w^2=8*v^4 → v.val%2=0) X W V diff
  rcases chart with h | h
  · subst U
    have zero := (by decide : ∀ v : ZMod 16, v.val%2=0 → 8*v^4=0) V evenV
    rw [zero] at diff
    have evenX : X.val%2=0 := by
      rcases hr with h | h <;> rw [h] at diff
      · exact (by decide : ∀ x w : ZMod 16, x^2-5*w^2=0 → x.val%2=0) X W diff
      · exact (by decide : ∀ x w : ZMod 16, x^2-13*w^2=0 → x.val%2=0) X W diff
    dsimp [X] at evenX
    rcases hr with h | h <;> rw [h] at evenX
    · exact (by decide : ∀ a v : ZMod 16, v.val%2=0 → (5-a*v^2).val%2 ≠ 0) _ _ evenV evenX
    · exact (by decide : ∀ a v : ZMod 16, v.val%2=0 → (13-a*v^2).val%2 ≠ 0) _ _ evenV evenX
  · subst V; revert evenV; decide

end DyadicDescent
#print axioms DyadicDescent.unit_quartic_congruence
#print axioms DyadicDescent.quartic_mod_sixteen_exclusion
#print axioms DyadicDescent.quartic_five_mod_eight_exclusion

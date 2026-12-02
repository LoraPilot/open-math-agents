import SplitTwistResidues

/-! Simultaneous congruences for the squareclass label of a second descent. -/
namespace DyadicDescent

theorem split_twist_congruence {F : Type} {Γ R S : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F] [CommRing S]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* S) (a B r d : R)
    (ur : IsUnit r) (ud : IsUnit d)
    (sol : SolubleSplitTwist F (algebraMap R F a) (algebraMap R F B)
      (algebraMap R F r) (algebraMap R F d)) :
    ∃ U V X Y : S, (U=1 ∨ V=1) ∧
      q r*U^2-(q a+2*q B)*V^2=q d*X^2 ∧ q r*U^2-(q a-2*q B)*V^2=q r*q d*Y^2 := by
  let j := algebraMap R F
  obtain ⟨u,v,x,y,n,hx,hy⟩ := sol
  simp only [Algebra.algebraMap_self,RingHom.id_apply] at hx hy
  obtain ⟨t,_,U,V,hU,hV,chart⟩ := normalize_quartic_pair ν ints u v n
  have lift (c e : R) (w : F) (unit : IsUnit e) (h : j r*u^2-j c*v^2=j e*w^2) :
      ∃ W : R, r*U^2-c*V^2=e*W^2 := by
    have eq : j (r*U^2-c*V^2)=j e*(t*w)^2 := by
      simp only [j,map_sub,map_mul,map_pow,hU,hV]
      linear_combination t^2*h
    have small := ints.map_le_one (r*U^2-c*V^2)
    change ν (j _) ≤ 1 at small
    rw [eq,map_mul,map_pow,ints.one_of_isUnit unit,one_mul] at small
    obtain ⟨W,hW⟩ := ints.exists_of_le_one (show ν (t*w) ≤ 1 by
      by_contra! big
      exact (not_lt_of_ge small) (one_lt_pow₀ big (by decide)))
    exact ⟨W,ints.hom_inj (by rw [map_mul,map_pow,hW]; exact eq)⟩
  obtain ⟨X,hX⟩ := lift (a+2*B) d x ud (by simpa [j,map_ofNat] using hx)
  obtain ⟨Y,hY⟩ := lift (a-2*B) (r*d) y (ur.mul ud) (by simpa [j,map_ofNat] using hy)
  refine ⟨q U,q V,q X,q Y,?_,?_,?_⟩
  · rcases chart with h | h
    · exact Or.inl (h ▸ map_one q)
    · exact Or.inr (h ▸ map_one q)
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg q hX
  · simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat] using congrArg q hY

/-- The first quartic for (a,B,r)=(4,1,3) has a rational point (0,1,2).
Every soluble second label at 2 has odd valuation modulo squares. Here the
unit representatives are eliminated simultaneously in the two charts. -/
theorem split_twist_four_one_three_excludes_units {F : Type} {Γ R : Type*}
    [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 8) (a B r d : R)
    (ur : IsUnit r) (ud : IsUnit d) (ha : q a=4) (hB : q B=1) (hr : q r=3) :
    ¬ SolubleSplitTwist F (algebraMap R F a) (algebraMap R F B)
      (algebraMap R F r) (algebraMap R F d) := by
  intro sol
  obtain ⟨U,V,X,Y,chart,hx,hy⟩ := split_twist_congruence ν ints q a B r d ur ud sol
  rw [ha,hB,hr] at hx hy
  obtain ⟨inv,hInv⟩ := isUnit_iff_exists_inv.mp (ud.map q)
  have odd := (by decide : ∀ i j : ZMod 8, i*j=1 → i.val%2=1) _ _ hInv
  rcases chart with h | h
  · subst U
    exact (by decide : ∀ d v x y : ZMod 8, d.val%2=1 →
      3*1^2-(4+2*1)*v^2=d*x^2 → 3*1^2-(4-2*1)*v^2≠3*d*y^2) _ _ _ _ odd hx hy
  · subst V
    exact (by decide : ∀ d u x y : ZMod 8, d.val%2=1 →
      3*u^2-(4+2*1)*1^2=d*x^2 → 3*u^2-(4-2*1)*1^2≠3*d*y^2) _ _ _ _ odd hx hy

end DyadicDescent
#print axioms DyadicDescent.split_twist_congruence
#print axioms DyadicDescent.split_twist_four_one_three_excludes_units

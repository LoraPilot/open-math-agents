import CubicGrowthAtTwo

/-! Independent coherent towers at the unshifted dyadic levels after base change. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_independent_restricted_towers (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k m : ℕ) (odd : ¬ 2 ∣ m) (extDegree : Module.finrank L M = m*2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∃ X Y : ℕ → ((E.baseChange L).baseChange M).tateShafarevich,
      (∀ i, 2 • X (i+1) = X i) ∧ (∀ i, 2 • Y (i+1) = Y i) ∧
      ∀ i, addOrderOf (X i) = 2^(i+1) ∧ addOrderOf (Y i) = 2^(i+1) ∧
        ∀ u v : ℕ, u • X i + v • Y i = 0 → 2^(i+1) ∣ u ∧ 2^(i+1) ∣ v := by
  classical
  obtain rational | ⟨C,big,deep⟩ := cubic_growth_at_two E L degree M k m odd extDegree S nz two step
  · exact Or.inl rational
  right
  have enough : 1 < (C.erase 0).card := by
    by_cases h : 0 ∈ C
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  obtain ⟨x,y,hx,hy,distinct⟩ := Finset.one_lt_card_iff.mp enough
  obtain ⟨nx,cx⟩ := Finset.mem_erase.mp hx
  obtain ⟨ny,cy⟩ := Finset.mem_erase.mp hy
  obtain ⟨tx,X,sx,halfX⟩ := deep x cx
  obtain ⟨ty,Y,sy,halfY⟩ := deep y cy
  subst x; subst y
  refine ⟨X,Y,halfX,halfY,fun i => ⟨TowerSplitting.level_order X nx tx halfX i,
    TowerSplitting.level_order Y ny ty halfY i,?_⟩⟩
  apply independent_tower_relation X Y halfX halfY
  intro u v rel
  have reduce (j : ℕ) (z : ((E.baseChange L).baseChange M).tateShafarevich)
      (hz : 2 • z = 0) : j • z = (j%2) • z := by
    conv_lhs => rw [← Nat.mod_add_div j 2,add_smul,Nat.mul_comm 2,mul_smul,hz,smul_zero,add_zero]
  rw [reduce u _ tx,reduce v _ ty] at rel
  have sum : X 0 + Y 0 ≠ 0 := by
    intro h
    apply distinct
    have : X 0 + Y 0 = Y 0 + Y 0 := h.trans ((two_nsmul _).symm.trans ty).symm
    exact add_right_cancel this
  rcases (show u%2=0 ∨ u%2=1 by omega) with hu|hu <;>
    rcases (show v%2=0 ∨ v%2=1 by omega) with hv|hv <;> simp [hu,hv,nx,ny,sum] at rel
  all_goals omega

end DyadicDescent
#print axioms DyadicDescent.cubic_independent_restricted_towers

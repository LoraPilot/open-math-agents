import CubicTowerAlternative
import OddShaDetection

/-! Quadratic Sha growth in the cyclic cubic trace-zero case persists across
a finite base change, with a bounded change of the level tested. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_growth_after_finite_restriction (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k m : ℕ) (odd : ¬ 2 ∣ m) (extDegree : Module.finrank L M = m*2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∀ i : ℕ, let d := 2^(i+1)
             Nonempty ((Fin d × Fin d) ↪ {x : ((E.baseChange L).baseChange M).tateShafarevich //
               (d*2^k) • x = 0}) := by
  obtain rational | growth := @cubic_tower_rational_or_rank_two E L _ normal _ degree S nz two step
  · exact Or.inl rational
  right
  intro i d
  obtain ⟨e⟩ := growth i
  let f := numberFieldShaRestriction (E.baseChange L) M
  let y (u : Fin d × Fin d) := ((e u).property.2 k).choose
  have lift (u) : (2^k : ℕ) • y u = (e u).val := ((e u).property.2 k).choose_spec
  refine ⟨⟨fun u => ⟨f (y u),?_⟩,?_⟩⟩
  · rw [←map_nsmul,mul_smul,lift,(e u).property.1,map_zero]
  · intro u v h
    have same : f (y u) = f (y v) := congrArg Subtype.val h
    have kill : f (y u-y v) = 0 := by rw [map_sub,same,sub_self]
    have ann := degree_kills_sha_restriction_kernel (E.baseChange L) M _ kill
    rw [extDegree,mul_smul,smul_sub,lift,lift] at ann
    let x := (e u).val - (e v).val
    have tors : d • x = 0 := by
      dsimp [x]; rw [smul_sub,(e u).property.1,(e v).property.1,sub_self]
    have div := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show m • x = 0 from ann))
    have cop : Nat.Coprime d m := (Nat.prime_two.coprime_pow_of_not_dvd odd).symm
    rw [cop.gcd_eq_one] at div
    have zero : x = 0 := by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp div
    exact e.injective (Subtype.ext (sub_eq_zero.mp zero))

theorem cubic_growth_after_restriction (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k : ℕ) (extDegree : Module.finrank L M = 2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∀ i : ℕ, let d := 2^(i+1)
             Nonempty ((Fin d × Fin d) ↪ {x : ((E.baseChange L).baseChange M).tateShafarevich //
               (d*2^k) • x = 0}) := by
  exact cubic_growth_after_finite_restriction E L degree M k 1 (by decide)
    (by simpa using extDegree) S nz two step

end DyadicDescent
#print axioms DyadicDescent.cubic_growth_after_restriction
#print axioms DyadicDescent.cubic_growth_after_finite_restriction

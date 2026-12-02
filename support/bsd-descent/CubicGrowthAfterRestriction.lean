import CubicTowerAlternative
import OddShaDetection

/-! Quadratic Sha growth in the cyclic cubic trace-zero case persists across
a finite base change, with a bounded change of the level tested. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_growth_with_coherent_lifts (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k m : ℕ) (odd : ¬ 2 ∣ m) (extDegree : Module.finrank L M = m*2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∀ i : ℕ, let d := 2^(i+1)
             Nonempty ((Fin d × Fin d) ↪ {x : ((E.baseChange L).baseChange M).tateShafarevich //
               (d*2^k) • x = 0 ∧ ∃ t : ℕ → _, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n}) := by
  obtain rational | growth := @cubic_tower_rational_or_coherent_rank_two E L _ normal _ degree S nz two step
  · exact Or.inl rational
  right
  intro i d
  obtain ⟨e⟩ := growth i
  let f := numberFieldShaRestriction (E.baseChange L) M
  let t (u : Fin d × Fin d) := (e u).property.2.choose
  have half (u n) : 2 • t u (n+1) = t u n := (e u).property.2.choose_spec.2 n
  let y (u : Fin d × Fin d) := t u k
  have down (u) (n : ℕ) : (2^n : ℕ) • t u n = (e u).val := by
    induction n with
    | zero => simpa using (e u).property.2.choose_spec.1
    | succ n ih => rw [pow_succ,mul_smul,half,ih]
  have lift (u) : (2^k : ℕ) • y u = (e u).val := down u k
  refine ⟨⟨fun u => ⟨f (y u),?_,fun n => f (t u (k+n)),rfl,?_⟩,?_⟩⟩
  · rw [←map_nsmul,mul_smul,lift,(e u).property.1,map_zero]
  · intro n
    rw [←map_nsmul,←Nat.add_assoc,half]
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

theorem cubic_growth_at_lift_depth (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k m : ℕ) (odd : ¬ 2 ∣ m) (extDegree : Module.finrank L M = m*2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∀ i h : ℕ, let d := 2^(i+1)
             Nonempty ((Fin d × Fin d) ↪ {x : ((E.baseChange L).baseChange M).tateShafarevich //
               (d*2^k) • x = 0 ∧ ∃ z, (2^h : ℕ) • z = x}) := by
  obtain rational | growth := cubic_growth_with_coherent_lifts E L degree M k m odd extDegree S nz two step
  · exact Or.inl rational
  right
  intro i h d
  obtain ⟨e⟩ := growth i
  refine ⟨⟨fun u => ⟨(e u).val,(e u).property.1,?_⟩,?_⟩⟩
  · obtain ⟨t,start,half⟩ := (e u).property.2
    refine ⟨t h,?_⟩
    induction h with
    | zero => simpa using start
    | succ h ih => rw [pow_succ,mul_smul,half,ih]
  · intro u v eq
    exact e.injective (Subtype.ext (congrArg (fun z : {x : ((E.baseChange L).baseChange M).tateShafarevich // (d*2^k) • x = 0 ∧ ∃ y, (2^h : ℕ) • y = x} => z.val) eq))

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
  obtain rational | growth := cubic_growth_at_lift_depth E L degree M k m odd extDegree S nz two step
  · exact Or.inl rational
  right
  intro i d
  obtain ⟨e⟩ := growth i 0
  exact ⟨e.trans ⟨fun x => ⟨x.val,x.property.1⟩,fun x y eq =>
    Subtype.ext (congrArg (fun w : {z : ((E.baseChange L).baseChange M).tateShafarevich // (d*2^k) • z = 0} => w.val) eq)⟩⟩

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
#print axioms DyadicDescent.cubic_growth_at_lift_depth
#print axioms DyadicDescent.cubic_growth_with_coherent_lifts

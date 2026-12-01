import RelativeTowerDegree

/-! Exact orders of all surviving levels after finite restriction. -/
namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve CategoryTheory

theorem relative_tower_order {K L : Type} [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (E : Affine K) (S : ℕ → E.tateShafarevich)
    (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i) :
    let r := (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (X := E.galoisRepresentation) (𝟙 _) 1).hom
    ∃ k : ℕ, 2^k ∣ Module.finrank K L ∧ (∀ i < k, r (S i).val = 0) ∧
      ∀ i, addOrderOf (r (S (k+i)).val) = 2^(i+1) := by
  classical
  intro r
  let T := fun i => r (S i).val
  have st (i : ℕ) : 2 • T (i+1) = T i := by
    change 2 • r (S (i+1)).val = r (S i).val
    rw [←map_nsmul]
    exact congrArg r (congrArg Subtype.val (step i))
  let d := Module.finrank K L
  have pos : 0 < d := Module.finrank_pos
  have live : ∃ i, T i ≠ 0 := by
    refine ⟨d,fun h => ?_⟩
    have le := Nat.le_of_dvd pos (relative_tower_splitting_degree E S nz bot step d h)
    have lt : d < 2^(d+1) := by exact Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (show d+1 < 2^(d+1) from Nat.lt_two_pow_self).le
    exact (Nat.not_le_of_lt lt) le
  let k := Nat.find live
  have early (i : ℕ) (hi : i < k) : T i = 0 := Classical.not_not.mp (Nat.find_min live hi)
  have killed : 2 • T k = 0 ∧ 2^k ∣ d := by
    cases eq : k with
    | zero =>
      constructor
      · change 2 • r (S 0).val = 0
        rw [←map_nsmul,show 2 • (S 0).val = 0 from congrArg Subtype.val bot,map_zero]
      · simp
    | succ j =>
      have e := early j (by omega)
      exact ⟨(st j).trans e,relative_tower_splitting_degree E S nz bot step j e⟩
  refine ⟨k,killed.2,early,fun i => ?_⟩
  apply TowerSplitting.level_order (fun n => T (k+n)) _ _ _ i
  · simpa using Nat.find_spec live
  · simpa using killed.1
  · intro n
    exact st (k+n)

end DyadicDescent
#print axioms DyadicDescent.relative_tower_order

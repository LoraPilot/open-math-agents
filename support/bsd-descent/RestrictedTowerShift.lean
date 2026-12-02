import RelativeTowerDegree

/-! A finite splitting extension removes only a bounded initial segment of a tower. -/
namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve CategoryTheory

theorem restricted_tower_shift {K L : Type} [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (E : Affine K) (S : ℕ → E.tateShafarevich)
    (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i)
    (m : ℕ) (bound : ¬ 2^(m+1) ∣ Module.finrank K L) :
    let T := fun i => (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 1).hom (S i).val
    ∃ k ≤ m, (∀ i < k, T i = 0) ∧ T k ≠ 0 ∧ 2 • T k = 0 ∧
      ∀ n : ℕ, 2 • T (k+n+1) = T (k+n) := by
  classical
  intro T
  have hm : T m ≠ 0 := fun h => bound (relative_tower_splitting_degree E S nz bot step m h)
  have ex : ∃ k, T k ≠ 0 := ⟨m,hm⟩
  let k := Nat.find ex
  have earlier (i : ℕ) (hi : i < k) : T i = 0 := not_not.mp (Nat.find_min ex hi)
  have half (i : ℕ) : 2 • T (i+1) = T i := by
    dsimp only [T]
    rw [← map_nsmul]
    exact congrArg _ (congrArg Subtype.val (step i))
  refine ⟨k,Nat.find_min' ex hm,earlier,Nat.find_spec ex,?_,fun n => half _⟩
  cases h : k with
  | zero =>
    dsimp only [T]
    rw [← map_nsmul]
    simpa using congrArg (fun s : E.tateShafarevich =>
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
        (𝟙 _) 1).hom s.val) bot
  | succ i => exact (half i).trans (earlier i (by omega))

end DyadicDescent
#print axioms DyadicDescent.restricted_tower_shift

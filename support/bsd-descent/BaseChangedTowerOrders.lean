import OddShaDetection
import TowerSplitting

/-! Exact orders in a restricted Sha tower after its initial kernel. -/
namespace DyadicDescent
open WeierstrassCurve

theorem base_changed_tower_orders {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]
    (E : Affine F) (s : ℕ → E.tateShafarevich) (nz : s 0 ≠ 0)
    (bot : 2 • s 0 = 0) (half : ∀ i, 2 • s (i+1) = s i) :
    let r := numberFieldShaRestriction E K
    ∃ j : ℕ, 2^j ∣ Module.finrank F K ∧ (∀ i < j, r (s i) = 0) ∧
      ∀ n : ℕ, addOrderOf (r (s (j+n))) = 2^(n+1) := by
  classical
  intro r
  obtain ⟨i,hi,_,_⟩ := tower_survives_numberField E K s nz bot half
  have ex : ∃ k, r (s k) ≠ 0 := ⟨i,hi⟩
  let j := Nat.find ex
  have before (k : ℕ) (hk : k < j) : r (s k) = 0 := not_not.mp (Nat.find_min ex hk)
  have degree : 2^j ∣ Module.finrank F K := by
    cases h : j with
    | zero => simp
    | succ k =>
      rw [← TowerSplitting.level_order s nz bot half k]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (degree_kills_sha_restriction_kernel E K _ (before k (by omega)))
  refine ⟨j,degree,before,?_⟩
  let T := fun n => r (s (j+n))
  have start : T 0 ≠ 0 := by simpa [T,j] using Nat.find_spec ex
  have two : 2 • T 0 = 0 := by
    change 2 • r (s (j+0)) = 0
    rw [Nat.add_zero,←map_nsmul]
    cases h : j with
    | zero => rw [bot,map_zero]
    | succ k => rw [half]; exact before k (by omega)
  exact TowerSplitting.level_order T start two (fun n => by
    change 2 • r (s (j+n+1)) = r (s (j+n))
    rw [←map_nsmul,half])

end DyadicDescent
#print axioms DyadicDescent.base_changed_tower_orders

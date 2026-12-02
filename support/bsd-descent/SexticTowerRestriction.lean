import BaseChangedTowerOrders
import CubicNormalCore

namespace DyadicDescent
open WeierstrassCurve

/-- Restricting a cubic Sha tower to a sextic overfield loses at most its
bottom class. The same shift works at every level. -/
theorem sextic_tower_restriction {L K : Type} [Field L] [NumberField L]
    [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K]
    [FiniteDimensional L K] (cubic : Module.finrank ℚ L = 3)
    (sextic : Module.finrank ℚ K = 6)
    (E : Affine L) (s : ℕ → E.tateShafarevich) (nz : s 0 ≠ 0)
    (bot : 2 • s 0 = 0) (half : ∀ i, 2 • s (i+1) = s i) :
    let r := numberFieldShaRestriction E K
    (∀ n, addOrderOf (r (s n)) = 2^(n+1)) ∨
      (r (s 0) = 0 ∧ ∀ n, addOrderOf (r (s (n+1))) = 2^(n+1)) := by
  intro r
  have deg := Module.finrank_mul_finrank ℚ L K
  rw [cubic,sextic] at deg
  obtain ⟨j,dvd,before,orders⟩ := base_changed_tower_orders (K := K) E s nz bot half
  have hj : j ≤ 1 := by
    by_contra! h
    have d : 4 ∣ Module.finrank L K :=
      dvd_trans (pow_dvd_pow 2 (show 2 ≤ j by omega)) dvd
    omega
  interval_cases j
  · exact Or.inl (by simpa using orders)
  · exact Or.inr ⟨before 0 (by decide), by simpa [Nat.add_comm] using orders⟩

end DyadicDescent
#print axioms DyadicDescent.sextic_tower_restriction

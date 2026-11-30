import Mathlib.Algebra.Group.Hom.End

/-! Kummer values on one Frobenius. With surjective Frobenius minus identity on
geometric points, every torsion value comes from a division of a fixed point. -/

namespace DyadicDescent

theorem frobenius_kummer_values {M : Type*} [AddCommGroup M] (F : M →+ M)
    (lang : Function.Surjective (fun Q => F Q - Q)) (N : ℕ) (T : M) :
    N • T = 0 ↔ ∃ Q : M, F (N • Q) = N • Q ∧ F Q - Q = T := by
  constructor
  · intro tors
    obtain ⟨Q, rfl⟩ := lang T
    exact ⟨Q, sub_eq_zero.mp (by simpa [nsmul_sub] using tors), rfl⟩
  · rintro ⟨Q, fixed, rfl⟩
    rw [nsmul_sub, ← map_nsmul, fixed, sub_self]

/-- When Frobenius fixes the torsion, the local Kummer value detects divisibility
of the fixed point among fixed points, independently of the division chosen. -/
theorem frobenius_kummer_zero_iff {M : Type*} [AddCommGroup M] (F : M →+ M)
    (N : ℕ) (fixT : ∀ T : M, N • T = 0 → F T = T) (Q : M) :
    F Q - Q = 0 ↔ ∃ S : M, F S = S ∧ N • S = N • Q := by
  constructor
  · intro h
    exact ⟨Q, sub_eq_zero.mp h, rfl⟩
  · rintro ⟨S, fixed, same⟩
    have h := fixT (Q-S) (by rw [nsmul_sub, same, sub_self])
    rw [map_sub, fixed] at h
    exact sub_eq_zero.mpr (sub_left_inj.mp h)

end DyadicDescent
#print axioms DyadicDescent.frobenius_kummer_values
#print axioms DyadicDescent.frobenius_kummer_zero_iff

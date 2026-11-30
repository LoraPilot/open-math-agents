import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace DyadicDescent

/-- Lift a prescribed square root through the same embedding as its radicand. -/
theorem lift_prescribed_square_root {F L : Type} [Field F] [IsAlgClosed F] [Field L]
    (j : F →+* L) (a : F) (w : L) (hw : w^2 = j a) :
    ∃ x : F, j x = w ∧ x^2 = a := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
  have e : (j v)^2 = w^2 := by rw [←map_pow,hv,hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · exact ⟨v,h,hv⟩
  · exact ⟨-v,by rw [map_neg,h,neg_neg],by simpa using hv⟩

end DyadicDescent
#print axioms DyadicDescent.lift_prescribed_square_root

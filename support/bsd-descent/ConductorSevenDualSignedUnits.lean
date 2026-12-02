import ConductorSevenDualUnits
import ConductorSevenOrderSaturation
import ConductorSevenRealLabels

namespace DyadicDescent

/-- At the lowest real root, positivity picks out the four globally soluble dual units. -/
theorem seven_dual_signed_units {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (t r : L) (root : t^3+t^2-2*t-1 = 0) (gen : B.gen = t-2) (nr : r ≠ 0)
    (rep : r = 1 ∨ r = -1 ∨ r = t ∨ r = -t ∨ r = t+1 ∨ r = -(t+1) ∨
      r = t*(t+1) ∨ r = -(t*(t+1)))
    (real : ∀ e : L →ₐ[ℚ] ℝ, LocallySolubleQuartic ℝ (-2*(3*e t+1))
      ((3*e t+1)^2-4*(3*(e t)^2+2*e t-2)) (e r)) :
    LocallySolubleQuartic L (-2*(3*t+1)) ((3*t+1)^2-4*(3*t^2+2*t-2)) r := by
  obtain ⟨e,_,_,lo,_⟩ := seven_real_embeddings B t root gen
  have eq := congrArg e root
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_zero] at eq
  have pos := ((seven_real_label_tests _ _ eq ((map_ne_zero e).mpr nr)).2.mp (real e)).resolve_right lo.not_gt
  apply seven_dual_unit_points t r root
  rcases rep with a|a|a|a|a|a|a|a
  · exact Or.inl a
  · norm_num [a] at pos
  · rw [a] at pos; linarith
  · exact Or.inr (Or.inr (Or.inr a))
  · rw [a,map_add,map_one] at pos; linarith
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · rw [a,map_neg,map_mul,map_add,map_one] at pos
    have prod := mul_pos_of_neg_of_neg (show e t < 0 by linarith) (show e t+1 < 0 by linarith)
    linarith

end DyadicDescent
#print axioms DyadicDescent.seven_dual_signed_units

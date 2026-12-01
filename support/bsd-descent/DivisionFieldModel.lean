import OddDivisionIntermediateField
import DivisionRootVariableChange

namespace DyadicDescent
open WeierstrassCurve Polynomial

/-- Put any rational elliptic curve on a nonsingular two-isogeny descent model
over an intermediate field of degree one or three. -/
theorem odd_division_field_model (E : Affine ℚ) [E.IsElliptic] :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      ∃ (C : VariableChange L) (a b : L),
        C • E.baseChange L = descentModel a b ∧ b ≠ 0 ∧ a^2-4*b ≠ 0 := by
  obtain ⟨L,degree,r,hr⟩ := odd_two_division_intermediate_field E
  let F := E.baseChange L
  letI : F.IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  have root : aeval r F.Ψ₂Sq = 0 := by
    change aeval r (E.map (algebraMap ℚ L)).Ψ₂Sq = 0
    rw [map_Ψ₂Sq]
    change (E.Ψ₂Sq.map (algebraMap ℚ L)).eval r = 0
    rw [eval_map_algebraMap]
    exact hr
  refine ⟨L,degree,_,_,_,division_root_variable_change F r root,?_⟩
  exact division_root_model_nondegenerate F r root

end DyadicDescent
#print axioms DyadicDescent.odd_division_field_model

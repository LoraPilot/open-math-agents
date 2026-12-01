import DivisionRootModel
import GeneralIsogenyPoint
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange

namespace DyadicDescent
open WeierstrassCurve Polynomial

/-- The displayed descent model is obtained by an admissible change of Weierstrass
variables over the root field. -/
theorem division_root_variable_change {K : Type*} [Field K] [CharZero K]
    (E : Affine K) (r : K) (root : aeval r E.Ψ₂Sq = 0) :
    (⟨1,r,-E.a₁/2,-(E.a₁*r+E.a₃)/2⟩ : VariableChange K) • E =
      descentModel (3*r+E.b₂/4) (3*r^2+E.b₂*r/2+E.b₄/2) := by
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] at root
  rw [variableChange_def]
  ext <;> simp [descentModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄] <;>
    first | ring1 | linear_combination root/4

end DyadicDescent
#print axioms DyadicDescent.division_root_variable_change

import OddDivisionRoot
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic

namespace DyadicDescent
open Polynomial WeierstrassCurve

/-- Completing the square and translating a two-division root give the
source model for the general two-isogeny fiber calculation. -/
theorem division_root_model {K : Type*} [Field K] [CharZero K]
    (E : Affine K) (r : K) (root : aeval r E.Ψ₂Sq = 0) (x y : K) :
    E.Equation x y ↔
      (y + (E.a₁*x + E.a₃)/2)^2 =
        (x-r)^3 + (3*r + E.b₂/4)*(x-r)^2 +
          (3*r^2 + E.b₂*r/2 + E.b₄/2)*(x-r) := by
  simp [WeierstrassCurve.Ψ₂Sq] at root
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at *
  constructor <;> intro h
  · linear_combination h + root/4
  · linear_combination h - root/4

end DyadicDescent
#print axioms DyadicDescent.division_root_model

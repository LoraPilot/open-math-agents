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

/-- Both coefficients needed by the forward and dual fiber tests are
nonzero at a two-division root of an elliptic curve. -/
theorem division_root_model_nondegenerate {K : Type*} [Field K] [CharZero K]
    (E : Affine K) [E.IsElliptic] (r : K) (root : aeval r E.Ψ₂Sq = 0) :
    let a := 3*r + E.b₂/4
    let b := 3*r^2 + E.b₂*r/2 + E.b₄/2
    b ≠ 0 ∧ a^2-4*b ≠ 0 := by
  intro a b
  have disc := E.twoTorsionPolynomial_discr
  simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.discr] at disc
  simp [WeierstrassCurve.Ψ₂Sq] at root
  have eq : E.b₆ = -(4*r^3 + E.b₂*r^2 + 2*E.b₄*r) := by linear_combination root
  rw [eq] at disc
  have identity : 16*b^2*(a^2-4*b) = E.Δ := by
    dsimp [a,b]
    linear_combination disc/16
  have nz := identity.trans_ne E.isUnit_Δ.ne_zero
  constructor <;> intro h <;> simp [h] at nz

end DyadicDescent
#print axioms DyadicDescent.division_root_model
#print axioms DyadicDescent.division_root_model_nondegenerate

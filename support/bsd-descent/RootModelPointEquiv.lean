import DivisionRootModel
import GeneralIsogenyPoint

namespace DyadicDescent
open WeierstrassCurve Polynomial
open scoped Classical

/-- The two-division change of variables is a bijection on nonsingular points,
including the point at infinity. -/
noncomputable def root_model_point_equiv {K : Type*} [Field K] [CharZero K]
    (E : Affine K) [E.IsElliptic] (r : K) (root : aeval r E.Ψ₂Sq = 0) :
    E.Point ≃ (descentModel (3*r+E.b₂/4) (3*r^2+E.b₂*r/2+E.b₄/2)).Point := by
  let a := 3*r+E.b₂/4
  let b := 3*r^2+E.b₂*r/2+E.b₄/2
  obtain ⟨hb,hd⟩ := division_root_model_nondegenerate E r root
  have fw {x y : K} (h : E.Nonsingular x y) :
      (descentModel a b).Nonsingular (x-r) (y+(E.a₁*x+E.a₃)/2) :=
    model_smooth a b hb hd ((division_root_model E r root x y).mp h.1)
  have bw {x y : K} (h : (descentModel a b).Nonsingular x y) :
      E.Nonsingular (x+r) (y-(E.a₁*(x+r)+E.a₃)/2) := by
    apply E.equation_iff_nonsingular.mp
    apply (division_root_model E r root _ _).mpr
    simpa [a,b] using (model_eq a b x y).mp h.1
  exact {
    toFun := fun p => match p with
      | .zero => .zero
      | .some x y h => .some _ _ (fw h)
    invFun := fun p => match p with
      | .zero => .zero
      | .some x y h => .some _ _ (bw h)
    left_inv := by intro p; cases p <;> simp
    right_inv := by intro p; cases p <;> simp }

end DyadicDescent

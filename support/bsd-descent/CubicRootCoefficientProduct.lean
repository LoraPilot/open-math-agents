import DivisionRootModel

/-! Product of the three marked-root descent coefficients in a splitting field. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_root_coefficient_product {K L : Type*} [Field K] [Field L] [CharZero K]
    [CharZero L] (φ : K →+* L) (E : Affine K) {x y z : L}
    (roots : (E.twoTorsionPolynomial.map φ).roots = {x,y,z}) :
    let b := fun t : L => 3*t^2 + φ E.b₂*t/2 + φ E.b₄/2
    16*b x*b y*b z = -φ E.Δ := by
  intro b
  have ha : E.twoTorsionPolynomial.a ≠ 0 := by change (4 : K) ≠ 0; norm_num
  have h₁ := Cubic.b_eq_three_roots ha roots
  have h₂ := Cubic.c_eq_three_roots ha roots
  have h₃ := Cubic.discr_eq_prod_three_roots ha roots
  rw [E.twoTorsionPolynomial_discr] at h₃
  norm_num [twoTorsionPolynomial,map_ofNat] at h₁ h₂ h₃
  have h₄ : φ E.b₄ = 2*(x*y+x*z+y*z) := by linear_combination h₂/2
  dsimp [b]
  rw [h₁,h₄]
  linear_combination h₃/16

end DyadicDescent
#print axioms DyadicDescent.cubic_root_coefficient_product

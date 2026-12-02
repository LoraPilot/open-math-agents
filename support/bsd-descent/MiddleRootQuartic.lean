import CubicRootCoefficientProduct
import QuarticNormObstruction

/-! The real embedding sending the marked root to the middle root forces
a positive forward quartic label. -/
namespace DyadicDescent
open WeierstrassCurve

theorem middle_root_quartic_label_pos {K : Type} [Field K] [CharZero K] [Algebra K ℝ]
    (E : Affine ℚ) (a b r : K) (nr : r ≠ 0)
    (sol : LocallySolubleQuartic ℝ a b r) {x y z : ℝ}
    (roots : (E.twoTorsionPolynomial.map (algebraMap ℚ ℝ)).roots = {x,y,z})
    (xy : x < y) (yz : y < z)
    (marked : algebraMap K ℝ b = 3*y^2 + algebraMap ℚ ℝ E.b₂*y/2 + algebraMap ℚ ℝ E.b₄/2) :
    0 < algebraMap K ℝ r := by
  have ha : E.twoTorsionPolynomial.a ≠ 0 := by change (4 : ℚ) ≠ 0; norm_num
  have h₁ := Cubic.b_eq_three_roots ha roots
  have h₂ := Cubic.c_eq_three_roots ha roots
  norm_num [twoTorsionPolynomial,map_ofNat] at h₁ h₂
  have factor : algebraMap K ℝ b = (y-x)*(y-z) := by
    simp [marked]
    linear_combination y/2*h₁ + h₂/4
  have neg := factor.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr xy) (sub_neg.mpr yz))
  obtain ⟨u,v,eq⟩ := norm_of_soluble_ratio_quartic a b r nr sol
  by_contra! h
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg v),sq_nonneg u]

end DyadicDescent
#print axioms DyadicDescent.middle_root_quartic_label_pos

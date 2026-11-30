import GeneralIsogenyPoint

namespace DyadicDescent

/-- The two affine abscissas are complementary factors of the discriminant. -/
theorem local_affine_abscissa_product {F : Type*} [Field F] (a p k l : F)
    (rel : p^2 = k^2+a+l^2) :
    (2*k^2+a+2*p*k)*(2*k^2+a-2*p*k) = a^2-4*(k*l)^2 := by
  linear_combination -4*k^2*rel

theorem local_affine_abscissa_ne_zero {F : Type*} [Field F] (a p k l : F)
    (rel : p^2 = k^2+a+l^2) (hd : a^2-4*(k*l)^2 ≠ 0) :
    2*k^2+a+2*p*k ≠ 0 := by
  intro h
  apply hd
  rw [←local_affine_abscissa_product a p k l rel,h,zero_mul]

/-- The radical formula gives a point of the dual curve. -/
theorem local_affine_curve_equation {F : Type*} [Field F] (a p k l : F)
    (rel : p^2 = k^2+a+l^2) :
    let X := 2*k^2+a+2*p*k
    (2*k*X)^2 = X^3-2*a*X^2+(a^2-4*(k*l)^2)*X := by
  intro X
  rw [←local_affine_abscissa_product a p k l rel]
  unfold X
  ring

/-- The explicit affine witness lies in the nonsingular locus of the isogenous curve. -/
theorem local_affine_witness_smooth {F : Type*} [Field F] [CharZero F]
    (a b p k l : F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (prod : (k*l)^2=b) (rel : p^2=k^2+a+l^2) :
    let X := 2*k^2+a+2*p*k
    X ≠ 0 ∧ (descentModel (-2*a) (a^2-4*b)).Nonsingular X (2*k*X) := by
  intro X
  refine ⟨local_affine_abscissa_ne_zero a p k l rel (by rwa [prod]),?_⟩
  apply model_smooth _ _ hd
  · rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  · have eq := local_affine_curve_equation a p k l rel
    dsimp only at eq
    rw [prod] at eq
    linear_combination eq

end DyadicDescent
#print axioms DyadicDescent.local_affine_witness_smooth

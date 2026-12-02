import DyadicNormConic

/-! Lift a primitive diagonal-conic congruence by varying one odd coordinate.
The coefficient of that coordinate is a power of two times an odd unit. -/
namespace DyadicDescent

theorem dyadic_diagonal_lift (a c x k e : ℤ)
    (odd : Odd (a*x)) (residual : a*x^2+c = 8*k*e) :
    ∃ x' e' : ℤ, Odd (a*x') ∧ a*x'^2+c = 16*k*e' := by
  obtain ⟨j,hj⟩ := odd
  refine ⟨x+4*k*e,(j+1)*e+a*k*e^2,?_,?_⟩
  · exact ⟨j+2*a*k*e,by linear_combination hj⟩
  · linear_combination residual + 8*k*e*hj

end DyadicDescent
#print axioms DyadicDescent.dyadic_diagonal_lift

import SplitTwistNorms

/-! Residue-square tests for each of the three norm equations of a split twist.
The factor k² allows the tested coefficient to be normalized to a unit. -/
namespace DyadicDescent
open IsLocalRing

theorem split_twist_residue_test {K F : Type} {Γ R : Type*} [Field K] [Field F] [CharZero F]
    [Algebra K F] [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (a B r d : K) (nr : r ≠ 0) (nd : d ≠ 0)
    (sol : SolubleSplitTwist F a B r d) :
    let f := algebraMap K F
    ∀ s m : F, ((s,m) = (f r*f d,f r*(f a+2*f B)) ∨
      (s,m) = (f d,(f a-2*f B)/f r) ∨ (s,m) = (f r,-(4*f B)/f d)) →
    ∀ (k : F) (u : R), IsUnit u →
      ((¬ IsSquare (ν s)) ∧ (algebraMap R F u = m*k^2 ∨ algebraMap R F u = -m/s*k^2) ∨
       (¬ IsSquare (ν m)) ∧ algebraMap R F u = s*k^2) → IsSquare (residue R u) := by
  intro f s m pair k u unit test
  obtain ⟨one,two,three⟩ := norms_of_split_twist a B r d nr nd sol
  have rep : ∃ x y : F, x^2-s*y^2=m := by
    rcases pair with h | h | h <;> cases h
    · exact one
    · exact two
    · exact three
  obtain ⟨x,y,h⟩ := rep
  rcases test with ⟨odd,c | c⟩ | ⟨odd,c⟩
  · apply residue_square_of_ramified_norm ν ints s (k*x) (k*y) u unit odd
    rw [c]; linear_combination k^2*h
  · have ns : s ≠ 0 := by rintro rfl; exact odd (by simp)
    apply residue_square_of_ramified_norm ν ints s (k*y) (k*x/s) u unit odd
    rw [c]; field_simp [ns]; linear_combination -k^2*h
  · have ny : y ≠ 0 := by
      rintro rfl
      have sq : x^2=m := by simpa using h
      exact odd ⟨ν x,by rw [←sq,map_pow,pow_two]⟩
    apply residue_square_of_ramified_norm ν ints m (k*x/y) (k/y) u unit odd
    rw [c]; field_simp [ny]; linear_combination k^2*h

end DyadicDescent
#print axioms DyadicDescent.split_twist_residue_test

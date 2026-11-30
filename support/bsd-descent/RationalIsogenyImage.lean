import PrimeIsogenousSha

/-! The exceptional target point has a rational preimage on the prime twists.
Hence any failure of surjectivity detects the remaining descent squareclass. -/

namespace IsogenyFiber
open WeierstrassCurve.Affine
open scoped Classical

theorem descent_prime_of_isogeny_cokernel (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (ha : -(p : ℚ)^2 ≠ 0)
    (missing : ¬ Function.Surjective (twoIsogeny (-(p : ℚ)^2) ha)) :
    TwistCertificate.DescentPrime p := by
  classical
  by_contra no
  apply missing
  intro P
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some X Y h =>
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    by_cases hx : X = 0
    · subst X
      have hy : Y = 0 := by simpa using (on_curve _ _ _).mp h.1
      subst Y
      have e : (curve (-(p : ℚ)^2)).Equation p 0 := (on_curve _ _ _).mpr (by ring)
      refine ⟨.some p 0 (smooth _ ha e),?_⟩
      simp only [twoIsogeny,dif_neg pn,Point.some.injEq,imageX,imageY,zero_mul,and_true]
      field_simp [pn]; ring
    · have sq : IsSquare X := by
        by_contra ns
        apply no
        exact Or.inr ⟨hp,TwistCertificate.dual_two_of_nonsquare_abscissa p hp X Y
          (by convert (on_curve _ _ _).mp h.1 using 1; ring) ns⟩
      obtain ⟨t,ht⟩ := sq
      have tn : t ≠ 0 := fun z => hx (by simp [z] at ht; exact ht)
      obtain ⟨x,y,xn,e,ix,iy,_⟩ := fiber _ X Y t ha tn (by simpa [pow_two] using ht) h.1
      exact ⟨.some x y (smooth _ ha e),by simp [twoIsogeny,xn,ix,iy]⟩

theorem nonsquare_point_outside_image {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : a ≠ 0) (X Y : K) (h : (curve (-4*a)).Nonsingular X Y)
    (ns : ¬ IsSquare X) : Point.some X Y h ∉ Set.range (twoIsogeny a ha) := by
  rintro ⟨P,eq⟩
  cases P with
  | zero => simp [twoIsogeny] at eq
  | some x y e =>
    by_cases hx : x = 0
    · simp [twoIsogeny,hx] at eq
    · simp only [twoIsogeny,dif_neg hx,Point.some.injEq] at eq
      exact ns ⟨y/x,eq.1.symm.trans (by simpa [pow_two] using square_of_image a x y hx e.1)⟩

end IsogenyFiber
#print axioms IsogenyFiber.descent_prime_of_isogeny_cokernel
#print axioms IsogenyFiber.nonsquare_point_outside_image

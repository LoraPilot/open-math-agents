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

/-- Translation by an affine root, in the coordinates of the group law. -/
theorem root_add_abscissa {K : Type*} [Field K] [DecidableEq K]
    (a x y r : K) (h : (curve a).Nonsingular x y) (hr : (curve a).Nonsingular r 0)
    (hne : x ≠ r) :
    ∃ Y, ∃ H : (curve a).Nonsingular (r + (3*r^2+a)/(x-r)) Y,
      Point.some x y h + Point.some r 0 hr = Point.some _ Y H := by
  have e := (on_curve _ _ _).mp h.1
  have root := (on_curve _ _ _).mp hr.1
  have ab : (curve a).addX x r ((curve a).slope x r y 0) = r+(3*r^2+a)/(x-r) := by
    simp [addX,WeierstrassCurve.Affine.slope,hne,curve]
    field_simp [sub_ne_zero.mpr hne]
    linear_combination e - root
  rw [Point.add_of_X_ne hne, ← ab]
  exact ⟨_,_,rfl⟩

theorem square_abscissa_after_translation (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1)
    (x y : ℚ) (h : (curve (-(p : ℚ)^2)).Nonsingular x y) (hy : y ≠ 0) :
    ∃ T : (curve (-(p : ℚ)^2)).Point, T = -T ∧
      ∃ X Y, ∃ H : (curve (-(p : ℚ)^2)).Nonsingular X Y,
        Point.some x y h + T = Point.some X Y H ∧ IsSquare X := by
  have eq : y^2 = x^3-(p : ℚ)^2*x := by linear_combination (on_curve _ _ _).mp h.1
  have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have translate (r : ℚ) (root : r^3-(p : ℚ)^2*r = 0)
      (sq : IsSquare (r+(3*r^2-(p : ℚ)^2)/(x-r))) :
      ∃ T : (curve (-(p : ℚ)^2)).Point, T = -T ∧
        ∃ X Y, ∃ H : (curve (-(p : ℚ)^2)).Nonsingular X Y,
          Point.some x y h + T = Point.some X Y H ∧ IsSquare X := by
    have hr := smooth (-(p : ℚ)^2) (neg_ne_zero.mpr (pow_ne_zero 2 pn))
      ((on_curve _ r 0).mpr (by linear_combination -root))
    have ne : x ≠ r := by
      rintro rfl
      exact hy (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (eq.trans root))
    obtain ⟨Y,H,add⟩ := root_add_abscissa _ _ _ _ h hr ne
    exact ⟨.some r 0 hr,by rw [Point.neg_some,Point.some.injEq]; simp [negY,curve],_,Y,H,add,by simpa [sub_eq_add_neg] using sq⟩
  rcases TwistCertificate.source_translate_square p hp x y hy eq with sq|sq|sq|sq
  · exact ⟨0,by simp,x,y,h,add_zero _,sq⟩
  · apply translate 0 (by ring)
    simpa using sq
  · apply translate p (by ring)
    convert sq using 1; ring
  · apply translate (-p) (by ring)
    convert sq using 1; ring

end IsogenyFiber
#print axioms IsogenyFiber.descent_prime_of_isogeny_cokernel
#print axioms IsogenyFiber.nonsquare_point_outside_image
#print axioms IsogenyFiber.root_add_abscissa
#print axioms IsogenyFiber.square_abscissa_after_translation

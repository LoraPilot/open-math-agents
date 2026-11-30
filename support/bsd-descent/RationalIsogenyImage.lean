import PrimeIsogenousSha
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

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

theorem scaleDoubleModel_injective {K : Type*} [Field K] [CharZero K]
    (a : K) (ha : a ≠ 0) : Function.Injective (scaleDoubleModel a ha) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [scaleDoubleModel,Point.some.injEq]

/-- A rational point outside the doubles modulo two-torsion certifies the descent. -/
theorem descent_prime_of_primitive_point (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (P : (curve (-(p : ℚ)^2)).Point)
    (primitive : ∀ T : (curve (-(p : ℚ)^2)).Point, T = -T → ∀ Q, P+T ≠ Q+Q) :
    TwistCertificate.DescentPrime p := by
  let a := -(p : ℚ)^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  apply descent_prime_of_isogeny_cokernel p hp ha
  intro surj
  have notself : P ≠ -P := by
    intro h
    apply primitive P h 0
    calc P+P = P+(-P) := congrArg (P+·) h
         _ = 0+0 := by simp
  cases P with
  | zero => exact notself rfl
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      apply notself
      rw [Point.neg_some,Point.some.injEq]; simp [negY,curve]
    obtain ⟨T,ht,X,Y,H,add,sq⟩ := square_abscissa_after_translation p (by omega) x y h hy
    have hx : X ≠ 0 := by
      rintro rfl
      have yy : Y = 0 := by simpa using (on_curve _ _ _).mp H.1
      subst Y
      have self : Point.some 0 0 H = -Point.some 0 0 H := by
        rw [Point.neg_some,Point.some.injEq]; simp [negY,curve]
      rw [← add,neg_add_rev,← ht,add_comm T] at self
      exact notself (add_right_cancel self)
    obtain ⟨t,htsq⟩ := sq
    have tn : t ≠ 0 := fun e => hx (by simpa [e] using htsq)
    have eq : (curve (-4*(-4*a))).Equation (4*X) (8*Y) := by
      apply (on_curve _ _ _).mpr
      linear_combination 64*(on_curve a X Y).mp H.1
    obtain ⟨u,v,hu,ev,ix,iy,_⟩ := fiber (-4*a) (4*X) (8*Y) (2*t)
      (mul_ne_zero (by norm_num) ha) (mul_ne_zero (by norm_num) tn)
      (by rw [htsq]; ring) eq
    obtain ⟨Q,hQ⟩ := surj (.some u v (smooth _ (mul_ne_zero (by norm_num) ha) ev))
    apply primitive T ht Q
    apply scaleDoubleModel_injective a ha
    change twoIsogeny a ha Q = _ at hQ
    rw [add]
    have comp := dual_composition_points a ha Q
    rw [show (fun (x y : ℚ) => Classical.propDecidable (x = y)) = instDecidableEqRat from Subsingleton.elim _ _] at comp
    refine Eq.trans ?_ comp
    rw [hQ]
    simp only [scaleDoubleModel,twoIsogeny,dif_neg hu,ix,iy]

theorem primitive_of_positive_rank (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]
    (rank : 0 < Module.finrank ℤ M) :
    ∃ P : M, ∀ T : M, T = -T → ∀ Q : M, P+T ≠ Q+Q := by
  classical
  let N := Submodule.torsion ℤ M
  let B := Module.finBasis ℤ (M ⧸ N)
  have pos : 0 < Module.finrank ℤ (M ⧸ N) := by
    rwa [finrank_quotient_eq_of_le_torsion (show N ≤ Submodule.torsion ℤ M from le_rfl)]
  let i : Fin (Module.finrank ℤ (M ⧸ N)) := ⟨0,pos⟩
  obtain ⟨P,hP⟩ := N.mkQ_surjective (B i)
  let f := (B.coord i).comp N.mkQ
  have one : f P = 1 := by simp [f,hP]
  refine ⟨P,fun T ht Q eq => ?_⟩
  have hT := congrArg f ht
  have hQ := congrArg f eq
  simp only [map_neg,map_add,one] at hT hQ
  omega

theorem sha_layers_of_positive_rank (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    [Module.Finite ℤ (curve (-(p : ℚ)^2)).Point]
    (rank : 0 < Module.finrank ℤ (curve (-(p : ℚ)^2)).Point) (n : ℕ) :
    Nat.card {S : (curve (-(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 ∧
    Nat.card {S : (curve (4*(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  obtain ⟨P,hP⟩ := primitive_of_positive_rank _ rank
  have cert := descent_prime_of_primitive_point p hp P hP
  exact ⟨prime_sha_layer_card_of_certificate p cert n,prime_isogenous_sha_layer_card_of_certificate p cert n⟩

end IsogenyFiber
#print axioms IsogenyFiber.descent_prime_of_isogeny_cokernel
#print axioms IsogenyFiber.nonsquare_point_outside_image
#print axioms IsogenyFiber.root_add_abscissa
#print axioms IsogenyFiber.square_abscissa_after_translation
#print axioms IsogenyFiber.descent_prime_of_primitive_point
#print axioms IsogenyFiber.sha_layers_of_positive_rank

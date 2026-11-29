import KernelLift

namespace DyadicDescent

open ContinuousCohomology WeierstrassCurve.Affine
open scoped Classical

variable (E : WeierstrassCurve.Affine ℚ)
private noncomputable abbrev X := E.galoisRepresentation
private noncomputable abbrev Z := cocycles (X E) 1
private abbrev G := Field.absoluteGaloisGroup ℚ

/-- Correct a representative of a half-class without changing its class, so that
doubling agrees with the prescribed cocycle pointwise. -/
private theorem lift_half (half : ∀ P : X E, ∃ Q : X E, Q+Q=P)
    (c : Z E) (s : E.tateShafarevich) (h : s.val+s.val=π (X E) 1 c) :
    ∃ w : Z E, π (X E) 1 w = s.val ∧ ∀ g, DescentPrincipal.inhom _ w g +
      DescentPrincipal.inhom _ w g = DescentPrincipal.inhom _ c g := by
  obtain ⟨z,hz⟩ := DescentPrincipal.π_one_surjective (X E) s.val
  have zero : π (X E) 1 (z+z-c) = 0 := by rw [map_sub,map_add,hz,h,sub_self]
  obtain ⟨P,hP⟩ := DescentPrincipal.inhom_of_π_eq_zero _ zero
  obtain ⟨Q,rfl⟩ := half P
  obtain ⟨w,hw,hg⟩ := IsogenyFiber.subtract_principal E z Q
  refine ⟨w,hw.trans hz,fun g => ?_⟩
  have e := hP g
  unfold DescentPrincipal.inhom at e
  rw [map_sub,map_add] at e
  change DescentPrincipal.inhom _ z g + DescentPrincipal.inhom _ z g -
    DescentPrincipal.inhom _ c g = _ at e
  rw [map_add] at e
  rw [hg]
  abel_nf at e ⊢
  linear_combination (norm := abel) e

/-- Compatible cohomology classes admit simultaneously compatible representatives;
the values at level n lie in the geometric 2^(n+1)-torsion. -/
theorem compatible_representatives (half : ∀ P : X E, ∃ Q : X E, Q+Q=P)
    (s : ℕ → E.tateShafarevich) (bot : 2 • s 0 = 0) (step : ∀ n, 2 • s (n+1) = s n) :
    ∃ z : ℕ → Z E, (∀ n, π (X E) 1 (z n) = (s n).val) ∧
      (∀ n g, 2 • DescentPrincipal.inhom _ (z (n+1)) g = DescentPrincipal.inhom _ (z n) g) ∧
      ∀ n g, (2^(n+1) : ℕ) • DescentPrincipal.inhom _ (z n) g = 0 := by
  have bot' : (s 0).val+(s 0).val=π (X E) 1 0 := by
    rw [map_zero]; exact congrArg Subtype.val (by simpa only [two_nsmul] using bot)
  obtain ⟨z₀,h₀,hg₀⟩ := lift_half E half 0 (s 0) bot'
  let R (n : ℕ) := {z : Z E // π (X E) 1 z = (s n).val}
  have next (n) (r : R n) : ∃ q : R (n+1), ∀ g,
      2 • DescentPrincipal.inhom _ q.val g = DescentPrincipal.inhom _ r.val g := by
    have h : (s (n+1)).val+(s (n+1)).val=π (X E) 1 r.val := by
      rw [r.property]; exact congrArg Subtype.val (by simpa only [two_nsmul] using step n)
    obtain ⟨q,hq,hg⟩ := lift_half E half r.val _ h
    exact ⟨⟨q,hq⟩,fun g => (two_nsmul _).trans (hg g)⟩
  let r (n : ℕ) : R n := Nat.rec (motive := R) ⟨z₀,h₀⟩ (fun n v => (next n v).choose) n
  have compat (n g) : 2 • DescentPrincipal.inhom _ (r (n+1)).val g =
      DescentPrincipal.inhom _ (r n).val g := (next n (r n)).choose_spec g
  refine ⟨fun n => (r n).val,fun n => (r n).property,compat,?_⟩
  intro n g
  induction n with
  | zero =>
    change (2^1 : ℕ) • DescentPrincipal.inhom _ z₀ g = 0
    rw [pow_one,two_nsmul,hg₀]
    simp [DescentPrincipal.inhom]; rfl
  | succ n ih => rw [pow_succ (2 : ℕ) (n+1),mul_smul,compat,ih]

end DyadicDescent
#print axioms DyadicDescent.compatible_representatives

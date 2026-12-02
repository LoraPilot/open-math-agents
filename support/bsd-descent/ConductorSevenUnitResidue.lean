import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Reduction of the forward quartic modulo 7, with X = t - 2.
The cubic equation becomes X³ = 0 and the unit label t+1 becomes X+3. -/
namespace DyadicDescent
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_unit_no_primitive_residue (u v w : (ZMod 7)[X])
    (primitive : u.eval 0 ≠ 0 ∨ v.eval 0 ≠ 0) :
    ¬ X^3 ∣ (X+3)*w^2 - ((X+3)^2*u^4-2*(3*X)*(X+3)*u^2*v^2+4*X^2*v^4) := by
  rintro ⟨q,h⟩
  have first := congrArg (Polynomial.eval (0 : ZMod 7)) h
  simp at first
  have bottom : ∀ a b : ZMod 7, 3*b^2 - 3^2*a^4 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨zu,zw⟩ := bottom (u.eval 0) (w.eval 0) (by linear_combination first)
  obtain ⟨U,hU⟩ := (Polynomial.X_dvd_iff.mpr (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using zu) : X ∣ u)
  obtain ⟨W,hW⟩ := (Polynomial.X_dvd_iff.mpr (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using zw) : X ∣ w)
  rw [hU,hW] at h
  have factor : X^2 * ((X+3)*W^2 - ((X+3)^2*X^2*U^4-2*(3*X)*(X+3)*U^2*v^2+4*v^4) - X*q) = 0 := by
    linear_combination h
  have nz : (X^2 : (ZMod 7)[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have second := congrArg (Polynomial.eval (0 : ZMod 7)) ((mul_eq_zero.mp factor).resolve_left nz)
  simp at second
  have last : ∀ a b : ZMod 7, 3*b^2 - 4*a^4 = 0 → a = 0 := by decide
  exact primitive.elim (fun n => n zu) (fun n => n (last (v.eval 0) (W.eval 0) second))

end DyadicDescent
#print axioms DyadicDescent.seven_unit_no_primitive_residue

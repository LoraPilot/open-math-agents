import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Classical binary quartic invariants of the secant model of a split twist. -/
namespace DyadicDescent

theorem split_quartic_invariants {K : Type*} [Field K] (a B r d u x : K)
    (base : r*u^2-(a+2*B)=d*x^2) :
    let h := a-2*B
    let A := d^2*(r*u^2-h)
    let L := -4*r*d^2*u*x
    let C := r*(2*u^2*r*d+4*d^2*x^2)+2*h*r*d
    let M := -4*r^2*d*u*x
    let E := r^2*(r*u^2-h)
    let I := 12*A*E-3*L*M+C^2
    let J := 72*A*C*E+9*L*C*M-27*A*M^2-27*L^2*E-2*C^3
    (∀ s t : K, let D := r*t^2-d*s^2
                let N := u*D-2*t*(r*u*t-d*x*s)
                r*N^2-h*D^2=A*s^4+L*s^3*t+C*s^2*t^2+M*s*t^3+E*t^4) ∧
    I=16*(r*d)^2*(a^2+12*B^2) ∧ J= -128*(r*d)^3*a*(a^2-36*B^2) ∧
    4*I^3-J^2=1769472*(r*d)^6*B^2*(a^2-4*B^2)^2 := by
  intro h A L C M E I J
  have ha : a=r*u^2-d*x^2-2*B := by linear_combination -base
  refine ⟨fun s t => by dsimp [h,A,L,C,M,E]; ring,?_,?_,?_⟩ <;>
    dsimp [I,J,h,A,L,C,M,E] <;> rw [ha] <;> ring

/-- The short equation from the normalized quartic invariants, written in the
coordinates of the isogenous curve. The coordinate scales are units in characteristic zero. -/
theorem split_quartic_short_equation {K : Type*} [Field K] [CharZero K] (a B x y : K) :
    let I := 16*(a^2+12*B^2)
    let J := -128*a*(a^2-36*B^2)
    let X := 36*x-24*a
    let Y := 216*y
    (Y^2=X^3-27*I*X-27*J) ↔ y^2=x^3-2*a*x^2+(a^2-4*B^2)*x := by
  dsimp only
  constructor
  · intro eq
    linear_combination eq / 46656
  · intro eq
    linear_combination 46656*eq

end DyadicDescent
#print axioms DyadicDescent.split_quartic_invariants
#print axioms DyadicDescent.split_quartic_short_equation

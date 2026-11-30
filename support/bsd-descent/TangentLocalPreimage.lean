import TangentRadical
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace DyadicDescent

/-- A square root of the lifted abscissa explicitly inverts the normalized
dual isogeny. This formula also applies when the starting ordinate is zero. -/
theorem normalized_dual_preimage_radical {F : Type*} [Field F] [CharZero F]
    (a b k y : F) (nk : k ≠ 0) (hd : a^2-4*b ≠ 0)
    (curve : y^2=(k^2)^3+a*(k^2)^2+b*k^2) :
    let X := 2*k^2+a+2*y/k
    let Y := 2*k*X
    X ≠ 0 ∧ Y^2=X^3-2*a*X^2+(a^2-4*b)*X ∧
      (Y/X)^2/4=k^2 ∧ Y*(1-(a^2-4*b)/X^2)/8=y := by
  intro X Y
  have quad : X^2-(4*k^2+2*a)*X+(a^2-4*b)=0 := by
    unfold X
    field_simp
    linear_combination 4*curve
  have nx : X ≠ 0 := fun h => hd (by simpa [h] using quad)
  refine ⟨nx,?_,?_,?_⟩
  · unfold Y
    linear_combination -X*quad
  · unfold Y
    field_simp
    ring
  · have val : k*X=k*(2*k^2+a)+2*y := by unfold X; field_simp
    unfold Y
    field_simp
    linear_combination 4*X*val-2*k*quad

/-- A local square multiplier has norm -1/(2bYc), fixing the conjugation
sign needed to compare the local point with the global cochain. -/
theorem local_tangent_multiplier_norm {F : Type*} [Field F] [CharZero F]
    (b t X Y Z P w s c : F) (base : X^2=4*b*Y^2+t^2*Z^2)
    (pt : P^2=4*b+t^2*w^2) (ev : conicPolar b (t^2) X Y Z P 1 w=c*s^2)
    (good : 2*b*Y*c ≠ 0) (ns : s ≠ 0) (plus : X+t*Z ≠ 0) (minus : X-t*Z ≠ 0) :
    let l := fun q : F => (Y*(P+q*w)-(X+q*Z))/(s*(X+q*Z)*c)
    l t*l (-t)*(2*b*Y*c) = -1 := by
  have nc : c ≠ 0 := fun h => good (by simp [h])
  unfold conicPolar at ev
  dsimp
  simp only [neg_mul,←sub_eq_add_neg]
  field_simp [minus,plus,ns,nc]
  linear_combination (2*b*Y)*(base + Y^2*pt - 2*Y*ev) + c*s^2*base


theorem local_tangent_multiplier_root {F : Type*} [Field F] [CharZero F]
    (b t X Y Z P w s c v : F) (base : X^2=4*b*Y^2+t^2*Z^2)
    (pt : P^2=4*b+t^2*w^2) (ev : conicPolar b (t^2) X Y Z P 1 w=c*s^2)
    (vr : v^2=b*(X+t*Z)*c) (ns : s ≠ 0) (nc : c ≠ 0) (plus : X+t*Z ≠ 0) :
    let l := (Y*(P+t*w)-(X+t*Z))/(s*(X+t*Z)*c)
    (v*l)^2=(P+t*w)/2 := by
  intro l
  have eq : 2*b*(Y*(P+t*w)-(X+t*Z))^2=(X+t*Z)*(P+t*w)*(c*s^2) := by
    unfold conicPolar at ev
    linear_combination -(P+t*w)^2*base/2-(X+t*Z)^2*pt/2+(X+t*Z)*(P+t*w)*ev
  unfold l
  rw [mul_pow,vr,div_pow]
  field_simp [ns,nc,plus]
  linear_combination eq


/-- Multiplying by the local tangent multiplier preserves the fixed-root sign
and changes the complementary-root action to -B/k. -/
theorem local_tangent_radical_action {F : Type*} [Field F] (g : F ≃+* F)
    (m B v l e : F) (swap : Bool) (nv : v ≠ 0) (nl : l ≠ 0)
    (gv : g v=actOnTangentRadical m B e swap v)
    (gl : if swap then l*g l*m = -1 else g l=l) :
    g (v*l) = if swap then -e*B/(v*l) else e*(v*l) := by
  cases swap with
  | false => simp_all [actOnTangentRadical,mul_assoc]
  | true =>
    simp only [if_true] at gl ⊢
    rw [map_mul,gv]
    simp only [actOnTangentRadical,if_true]
    field_simp
    linear_combination e*B*gl


/-- On swapping the descent roots, the chord through the lifted point and
the two-torsion point at a+2B gives the conjugate lift, with B=k*l. -/
theorem local_swap_chord {F : Type*} [Field F] [CharZero F] (a p k l : F)
    (rel : p^2=k^2+a+l^2) (nk : k ≠ 0) (nx : 2*k^2+a+2*p*k ≠ 0) :
    let X := 2*k^2+a+2*p*k
    let Y := 2*k*X
    let e := a+2*k*l
    let X' := 2*l^2+a+2*p*l
    let Y' := -2*l*X'
    X ≠ e ∧ (Y/(X-e))^2+2*a-X-e=X' ∧ (Y/(X-e))*(X-X')-Y=Y' := by
  intro X Y e X' Y'
  have line : Y=(p+k+l)*(X-e) := by
    unfold Y X e
    linear_combination -2*k*rel
  have ne : X ≠ e := by
    intro he
    have zero : Y=0 := by simpa [he] using line
    exact (mul_ne_zero (mul_ne_zero (by norm_num : (2:F) ≠ 0) nk) nx) zero
  have slope : Y/(X-e)=p+k+l := (div_eq_iff (sub_ne_zero.mpr ne)).mpr line
  rw [slope]
  refine ⟨ne,?_,?_⟩
  · unfold X X' e
    linear_combination rel
  · unfold Y Y' X X'
    linear_combination 2*(k-l)*rel

end DyadicDescent
#print axioms DyadicDescent.normalized_dual_preimage_radical
#print axioms DyadicDescent.local_tangent_multiplier_norm
#print axioms DyadicDescent.local_tangent_multiplier_root
#print axioms DyadicDescent.local_tangent_radical_action
#print axioms DyadicDescent.local_swap_chord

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


/-- At s=0 the second quadric supplies an odd multiplier in t with the same norm as on s≠0. -/
theorem local_tangent_zero_multiplier {F : Type*} [Field F] [CharZero F]
    (b t X Y Z P w h c v : F) (nt : t ≠ 0) (nz : Z ≠ 0) (nc : c ≠ 0)
    (base : X^2=4*b*Y^2+t^2*Z^2) (cross : Y*P=X)
    (ev : conicPolar b (t^2) X Y Z P 1 w=0)
    (quad : 4*b*h^2=2*c*(X*P-4*b*Y))
    (vr : v^2=b*(X+t*Z)*c) :
    let l := fun q : F => h/(Z*q*c)
    (v*l t)^2=(P+t*w)/2 ∧ l t*l (-t)*(2*b*Y*c) = -1 := by
  intro l
  have diff : Y*(X*P-4*b*Y)=t^2*Z^2 := by linear_combination base+X*cross
  have y0 : Y ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 2 nz)) (by simpa using diff.symm)
  have wy : Y*w=Z := by
    unfold conicPolar at ev
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nt) nz)
    linear_combination diff-Y*ev
  have cert : 2*b*Y*h^2=c*t^2*Z^2 := by linear_combination Y*quad/2+c*diff
  constructor
  · unfold l
    rw [mul_pow,vr,div_pow]
    field_simp
    apply mul_left_cancel₀ y0
    linear_combination (X+t*Z)*cert-c*t^2*Z^2*(cross+t*wy)
  · unfold l
    field_simp
    linear_combination -cert


/-- An infinite quartic point on the tangent cover forces r to split locally.
After choosing the root t=w/u², the preimage label itself is a square. -/
theorem local_tangent_infinity_square {F : Type*} [Field F] [CharZero F]
    (b r X Y Z u w c s : F) (nr : r ≠ 0) (nu : u ≠ 0) (ny : Y ≠ 0) (nb : b ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (pt : w^2=r*u^4)
    (ev : conicPolar b r X Y Z (r*u^2) 0 w=c*s^2) :
    ∃ t : F, t^2=r ∧ IsSquare (b*(X+t*Z)*c) := by
  let t := w/u^2
  have tr : t^2=r := by unfold t; field_simp; linear_combination pt
  have wval : w=t*u^2 := by unfold t; field_simp
  have factor : (X+t*Z)*(X-t*Z)=4*b*Y^2 := by linear_combination base-Z^2*tr
  have nminus : X-t*Z ≠ 0 := fun h => (mul_ne_zero (mul_ne_zero (by norm_num : (4:F) ≠ 0) nb)
    (pow_ne_zero 2 ny)) (by simpa [h] using factor.symm)
  have eq : (X-t*Z)*r*u^2=c*s^2 := by
    unfold conicPolar at ev
    rw [wval] at ev
    linear_combination ev
  have ns : s ≠ 0 := fun h => (mul_ne_zero (mul_ne_zero nminus nr) (pow_ne_zero 2 nu)) (by simpa [h] using eq)
  refine ⟨t,tr,2*b*Y*t*u/s,?_⟩
  field_simp
  linear_combination -(X+t*Z)*eq+r*u^2*factor-4*b*Y^2*u^2*tr


/-- A square root of the tangent preimage abscissa supplies the two chord
parameters. The resulting lift is always affine away from the discriminant. -/
theorem local_chord_parameters {F : Type*} [Field F] [CharZero F]
    (a b t u w k B : F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (bs : B^2=b)
    (quartic : t^2*w^2=t^4*u^4-2*a*t^2*u^2+(a^2-4*b))
    (square : k^2=(t^2*u^2-a+t*w)/2) :
    let p := t*u
    let l := B/k
    k ≠ 0 ∧ k*l=B ∧ p^2=k^2+a+l^2 ∧
      2*k^2+a+2*p*k ≠ 0 ∧
      (2*k*(2*k^2+a+2*p*k))^2=(2*k^2+a+2*p*k)^3-2*a*(2*k^2+a+2*p*k)^2+
        (a^2-4*b)*(2*k^2+a+2*p*k) := by
  intro p l
  have q : (k^2)^2-(p^2-a)*k^2+b=0 := by
    unfold p; rw [square]; linear_combination quartic/4
  have nk : k ≠ 0 := fun h => hb (by simpa [h] using q)
  have rel : p^2=k^2+a+l^2 := by
    unfold l; field_simp; linear_combination -q-bs
  have curve : (p*k^2)^2=(k^2)^3+a*(k^2)^2+b*k^2 := by linear_combination -k^2*q
  have pre := normalized_dual_preimage_radical a b k (p*k^2) nk hd curve
  have cancel : 2*(p*k^2)/k=2*p*k := by field_simp
  dsimp only at pre
  rw [cancel] at pre
  exact ⟨nk,by unfold l; field_simp,rel,pre.1,pre.2.1⟩


/-- The same base-field rational expression is evaluated at both descent roots.
Its exceptional value is taken from the second quadric. -/
noncomputable def localTangentMultiplier {F : Type*} [Field F] [DecidableEq F]
    (X Y Z P w h c s t : F) : F :=
  if s=0 then h/(Z*t*c) else (Y*(P+t*w)-(X+t*Z))/(s*(X+t*Z)*c)

theorem local_multiplier_spec {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (b t X Y Z P w h c s v : F) (nt : t ≠ 0) (nz : Z ≠ 0) (nc : c ≠ 0)
    (good : 2*b*Y*c ≠ 0)
    (base : X^2=4*b*Y^2+t^2*Z^2) (pt : P^2=4*b+t^2*w^2)
    (ev : conicPolar b (t^2) X Y Z P 1 w=c*s^2) (cross : s*h=Y*P-X)
    (quad : 4*b*h^2=2*c*(X*P-4*b*Y)-c^2*s^2)
    (vr : v^2=b*(X+t*Z)*c) :
    let l := localTangentMultiplier X Y Z P w h c s
    (v*l t)^2=(P+t*w)/2 ∧ l t*l (-t)*(2*b*Y*c) = -1 := by
  intro l
  by_cases zero : s=0
  · subst s
    simpa [l,localTangentMultiplier] using local_tangent_zero_multiplier b t X Y Z P w h c v nt nz nc
      base (by linear_combination -cross) (by simpa using ev) (by simpa using quad) vr
  · have ny : Y ≠ 0 := fun hy => good (by simp [hy])
    have nb : b ≠ 0 := fun hb => good (by simp [hb])
    have fac : (X+t*Z)*(X-t*Z)=4*b*Y^2 := by linear_combination base
    have nonzero : (X+t*Z)*(X-t*Z) ≠ 0 := by rw [fac]; exact mul_ne_zero (mul_ne_zero (by norm_num) nb) (pow_ne_zero 2 ny)
    have plus := left_ne_zero_of_mul nonzero
    have minus := right_ne_zero_of_mul nonzero
    exact ⟨by simpa [l,localTangentMultiplier,zero] using local_tangent_multiplier_root b t X Y Z P w s c v base pt ev vr zero nc plus,
      by simpa [l,localTangentMultiplier,zero] using local_tangent_multiplier_norm b t X Y Z P w s c base pt ev good zero plus minus⟩
theorem map_localTangentMultiplier {F L : Type*} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (j : F →+* L) (X Y Z P w h c s t : F) :
    j (localTangentMultiplier X Y Z P w h c s t)=
      localTangentMultiplier (j X) (j Y) (j Z) (j P) (j w) (j h) (j c) (j s) (j t) := by
  by_cases zero : s=0 <;> simp [localTangentMultiplier,zero,map_div₀]


/-- Normalize any local lift with v nonzero to the affine chart v=1;
the same twist c and base point occur in the normalized equations. -/
theorem tangent_affine_chart {F : Type*} [Field F]
    (a b r X Y Z c u v s h : F) (nv : v ≠ 0) (nr : r ≠ 0) (nz : Z ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2)
    (cross : s*h=Y*(r*u^2-a*v^2)-X*v^2)
    (quad : 4*b*h^2=2*c*(X*(r*u^2-a*v^2)-4*b*Y*v^2)-c^2*s^2) :
    ∃ U W S H : F,
      r*W^2=r^2*U^4-2*a*r*U^2+(a^2-4*b) ∧
      conicPolar b r X Y Z (r*U^2-a) 1 W=c*S^2 ∧
      S*H=Y*(r*U^2-a)-X ∧ 4*b*H^2=2*c*(X*(r*U^2-a)-4*b*Y)-c^2*S^2 := by
  obtain ⟨w,cur,ev⟩ := tangent_quadrics_quartic_image a b r X Y Z c u v s h base nr nz cross quad
  refine ⟨u/v,w/v^2,s/v,h/v,?_,?_,?_,?_⟩
  · field_simp; linear_combination cur
  · unfold conicPolar at ev ⊢
    field_simp; linear_combination ev
  · field_simp; linear_combination cross
  · field_simp; linear_combination quad


/-- With either prescribed local square root, a lift at infinity gives
a square label or b times a square. -/
theorem infinity_label_for_either_root {F : Type*} [Field F] [CharZero F]
    (b r X Y Z u w c s t : F) (nr : r ≠ 0) (nu : u ≠ 0) (ny : Y ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (pt : w^2=r*u^4)
    (ev : conicPolar b r X Y Z (r*u^2) 0 w=c*s^2) (tr : t^2=r) :
    IsSquare (b*(X+t*Z)*c) ∨ ∃ q : F, b*(X+t*Z)*c=b*q^2 := by
  obtain ⟨t₀,h₀,q,sq⟩ := local_tangent_infinity_square b r X Y Z u w c s nr nu ny nb base pt ev
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (tr.trans h₀.symm) with same|other
  · exact Or.inl ⟨q,same ▸ sq⟩
  · subst t
    have prod : (b*(X+-t₀*Z)*c)*(b*(X+t₀*Z)*c)=b*(2*b*Y*c)^2 := by
      linear_combination b^2*c^2*base-b^2*c^2*Z^2*h₀
    rw [sq] at prod
    have nq : q ≠ 0 := by
      rintro rfl
      simp [nb,ny,nc] at prod
    refine Or.inr ⟨(2*b*Y*c)/q,?_⟩
    rw [div_pow,←mul_div_assoc,eq_div_iff (pow_ne_zero 2 nq)]
    linear_combination prod

end DyadicDescent
#print axioms DyadicDescent.normalized_dual_preimage_radical
#print axioms DyadicDescent.local_tangent_multiplier_norm
#print axioms DyadicDescent.local_tangent_multiplier_root
#print axioms DyadicDescent.local_tangent_radical_action
#print axioms DyadicDescent.local_swap_chord
#print axioms DyadicDescent.local_tangent_zero_multiplier
#print axioms DyadicDescent.local_tangent_infinity_square
#print axioms DyadicDescent.local_chord_parameters
#print axioms DyadicDescent.local_multiplier_spec
#print axioms DyadicDescent.map_localTangentMultiplier
#print axioms DyadicDescent.tangent_affine_chart
#print axioms DyadicDescent.infinity_label_for_either_root

import Mathlib.Algebra.Ring.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Tangent evaluations on the conic obtained by completing the descent quartic's square. -/

namespace DyadicDescent
variable {K : Type*} [CommRing K]

def conicPolar (b r x y z X Y Z : K) : K := x*X-4*b*y*Y-r*z*Z

theorem quartic_on_conic (a b r u v w : K)
    (h : r*w^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*b)*v^4) :
    conicPolar b r (r*u^2-a*v^2) (v^2) w (r*u^2-a*v^2) (v^2) w = 0 := by
  unfold conicPolar
  rw [show r*w*w=r*w^2 by ring,h]
  ring

/-- The ratio of two tangent evaluations has a fixed squareclass away from their zeros. -/
theorem conic_tangent_product (b r x y z X Y Z u v w : K)
    (hA : conicPolar b r x y z x y z = 0)
    (hB : conicPolar b r X Y Z X Y Z = 0)
    (hP : conicPolar b r u v w u v w = 0) :
    2*conicPolar b r x y z X Y Z * conicPolar b r x y z u v w * conicPolar b r X Y Z u v w =
      4*b*r*(x*(Y*w-Z*v)-y*(X*w-Z*u)+z*(X*v-Y*u))^2 := by
  let F := conicPolar b r
  have gram : 4*b*r*(x*(Y*w-Z*v)-y*(X*w-Z*u)+z*(X*v-Y*u))^2 =
      F x y z x y z * F X Y Z X Y Z * F u v w u v w +
      2*F x y z X Y Z * F x y z u v w * F X Y Z u v w -
      F x y z x y z * (F X Y Z u v w)^2 - F X Y Z X Y Z * (F x y z u v w)^2 -
      F u v w u v w * (F x y z X Y Z)^2 := by
    unfold F conicPolar
    ring
  simpa [F,hA,hB,hP] using gram.symm

/-- On the nonvanishing tangent chart, lifting the quartic point amounts to solving
two homogeneous quadrics after substituting X = r*u²-a*v² and Y = v². -/
theorem tangent_lift_quadrics {F : Type*} [Field F] (b r x y z X Y c s : F)
    (base : x^2=4*b*y^2+r*z^2) (nr : r ≠ 0) (nz : z ≠ 0) (ns : s ≠ 0) :
    (∃ W, X^2=4*b*Y^2+r*W^2 ∧ conicPolar b r x y z X Y W=c*s^2) ↔
    ∃ h, s*h=y*X-x*Y ∧ 4*b*h^2=2*c*(x*X-4*b*y*Y)-c^2*s^2 := by
  let L := x*X-4*b*y*Y-c*s^2
  have id : r*z^2*(X^2-4*b*Y^2)-L^2 =
      s^2*(2*c*(x*X-4*b*y*Y)-c^2*s^2)-4*b*(y*X-x*Y)^2 := by
    unfold L
    linear_combination -(X^2-4*b*Y^2)*base
  constructor
  · rintro ⟨W,point,tangent⟩
    have eq : L = r*z*W := by unfold L; unfold conicPolar at tangent; linear_combination tangent
    refine ⟨(y*X-x*Y)/s,by field_simp,?_⟩
    rw [eq] at id
    field_simp
    linear_combination id-r*z^2*point
  · rintro ⟨h,chart,quad⟩
    refine ⟨L/(r*z),?_,?_⟩
    · rw [←chart,←quad] at id
      field_simp
      linear_combination id
    · unfold conicPolar L
      field_simp
      ring

/-- At s=0 the two quadrics select a multiple of the tangent point.
The remaining square condition determines whether the fiber has a rational lift. -/
theorem tangent_lift_zero_fiber {F : Type*} [Field F] [CharZero F]
    (b r x y z X Y c : F) (base : x^2=4*b*y^2+r*z^2)
    (nb : b ≠ 0) (nr : r ≠ 0) (nz : z ≠ 0) :
    (∃ h : F, 0=y*X-x*Y ∧ 4*b*h^2=2*c*(x*X-4*b*y*Y)) ↔
      ∃ k : F, X=k*x ∧ Y=k*y ∧ IsSquare (c*k*r/(2*b)) := by
  constructor
  · rintro ⟨h,cross,quad⟩
    let k := (x*X-4*b*y*Y)/(r*z^2)
    have scale : k*(r*z^2)=x*X-4*b*y*Y := by unfold k; field_simp
    refine ⟨k,?_,?_,h/z,?_⟩
    · unfold k; field_simp
      linear_combination -X*base+4*b*y*cross
    · unfold k; field_simp
      linear_combination -Y*base+x*cross
    · rw [←scale] at quad
      field_simp
      linear_combination -quad/2
  · rintro ⟨k,rfl,rfl,h,sq⟩
    have eq := (div_eq_iff (mul_ne_zero (by norm_num) nb)).mp sq
    refine ⟨h*z,by ring,?_⟩
    linear_combination -2*z^2*eq-2*c*k*base

/-- Any soluble conic in this family admits a tangent base point in the z ≠ 0 chart. -/
theorem conic_basepoint_nonzero_z {F : Type*} [Field F] [CharZero F] (b r : F)
    (nb : b ≠ 0) (x y z : F) (n : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (base : x^2=4*b*y^2+r*z^2) :
    ∃ X Y Z : F, Z ≠ 0 ∧ X^2=4*b*Y^2+r*Z^2 := by
  by_cases h : z = 0
  · subst z
    have eq : x^2=4*b*y^2 := by simpa using base
    have nx : x ≠ 0 := by
      rintro rfl
      have ny : y ≠ 0 := by simpa using n
      simp [nb, ny] at eq
    refine ⟨x*(1+r),y*(1-r),2*x,mul_ne_zero (by norm_num) nx,?_⟩
    linear_combination (1-r)^2*eq
  · exact ⟨x,y,z,h,base⟩

/-- The homogeneous pair of quadrics has no projective point over u = v = 0. -/
theorem tangent_projection_defined {F : Type*} [Field F] [CharZero F]
    (a b r x y c u v s h : F) (nb : b ≠ 0) (nc : c ≠ 0)
    (point : u ≠ 0 ∨ v ≠ 0 ∨ s ≠ 0 ∨ h ≠ 0)
    (cross : s*h=y*(r*u^2-a*v^2)-x*v^2)
    (quad : 4*b*h^2=2*c*(x*(r*u^2-a*v^2)-4*b*y*v^2)-c^2*s^2) :
    u ≠ 0 ∨ v ≠ 0 := by
  by_contra! zeros
  obtain ⟨rfl,rfl⟩ := zeros
  simp at cross quad point
  rcases cross with hs | hh
  · simp [hs, nb] at quad
    simp [hs, quad] at point
  · simp [hh, nc] at quad
    simp [hh, quad] at point

/-- Project the homogeneous tangent quadrics to the descent quartic even at s = 0. -/
theorem tangent_quadrics_quartic_image {F : Type*} [Field F]
    (a b r x y z c u v s h : F) (base : x^2=4*b*y^2+r*z^2)
    (nr : r ≠ 0) (nz : z ≠ 0)
    (cross : s*h=y*(r*u^2-a*v^2)-x*v^2)
    (quad : 4*b*h^2=2*c*(x*(r*u^2-a*v^2)-4*b*y*v^2)-c^2*s^2) :
    ∃ w, r*w^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*b)*v^4 ∧
      conicPolar b r x y z (r*u^2-a*v^2) (v^2) w=c*s^2 := by
  let X := r*u^2-a*v^2
  let Y := v^2
  let L := x*X-4*b*y*Y-c*s^2
  have id : r*z^2*(X^2-4*b*Y^2)-L^2 =
      s^2*(2*c*(x*X-4*b*y*Y)-c^2*s^2)-4*b*(y*X-x*Y)^2 := by
    unfold L
    linear_combination -(X^2-4*b*Y^2)*base
  change s*h=y*X-x*Y at cross
  change 4*b*h^2=2*c*(x*X-4*b*y*Y)-c^2*s^2 at quad
  rw [←cross,←quad] at id
  refine ⟨L/(r*z),?_,?_⟩
  · rw [show r^2*u^4-2*a*r*u^2*v^2+(a^2-4*b)*v^4=X^2-4*b*Y^2 by unfold X Y; ring]
    field_simp
    linear_combination -id
  · change x*X-4*b*y*Y-r*z*(L/(r*z))=c*s^2
    unfold L
    field_simp
    ring

/-- Changing the tangent point rescales the twist by a single field element
independent of the point at which the tangents are evaluated. -/
theorem tangent_change_twist {F : Type*} [Field F] [CharZero F]
    (b r x y z X Y Z u v w c s : F)
    (hA : conicPolar b r x y z x y z = 0)
    (hB : conicPolar b r X Y Z X Y Z = 0)
    (hP : conicPolar b r u v w u v w = 0)
    (sep : conicPolar b r x y z X Y Z ≠ 0)
    (nc : c ≠ 0) (ns : s ≠ 0)
    (ev : conicPolar b r x y z u v w = c*s^2) :
    ∃ t : F, conicPolar b r X Y Z u v w =
      (2*b*r*conicPolar b r x y z X Y Z*c)*t^2 := by
  let d := conicPolar b r x y z X Y Z
  let e := conicPolar b r X Y Z u v w
  let det := x*(Y*w-Z*v)-y*(X*w-Z*u)+z*(X*v-Y*u)
  have gram := conic_tangent_product b r x y z X Y Z u v w hA hB hP
  rw [ev] at gram
  change 2*d*(c*s^2)*e = 4*b*r*det^2 at gram
  change d ≠ 0 at sep
  refine ⟨det/(d*c*s),?_⟩
  change e = (2*b*r*d*c)*(det/(d*c*s))^2
  field_simp
  linear_combination gram/2


/-- Multiplying the twist by a square gives an invertible change of the two lift coordinates,
including where either coordinate vanishes. -/
theorem tangent_lift_squareclass {F : Type*} [Field F] (b D L c k : F) (nk : k ≠ 0) :
    (∃ s h : F, s*h=D ∧ 4*b*h^2=2*c*L-c^2*s^2) ↔
    ∃ s h : F, s*h=D ∧ 4*b*h^2=2*(c*k^2)*L-(c*k^2)^2*s^2 := by
  constructor
  · rintro ⟨s,h,cross,quad⟩
    refine ⟨s/k,k*h,?_,?_⟩
    · rw [←cross]; field_simp
    · field_simp
      linear_combination quad
  · rintro ⟨s,h,cross,quad⟩
    refine ⟨s*k,h/k,?_,?_⟩
    · rw [←cross]; field_simp
    · field_simp
      linear_combination quad


/-- On the affine quartic chart over a square root t of the descent parameter,
the tangent at (t,0,-1) gives 2t times the abscissa of an isogeny preimage. -/
theorem split_tangent_isogeny_preimage {F : Type*} [Field F] [CharZero F]
    (a b t u w : F) (hb : b ≠ 0)
    (quartic : t^2*w^2=t^4*u^4-2*a*t^2*u^2+(a^2-4*b)) :
    ∃ x y : F, x ≠ 0 ∧ y^2=x^3+a*x^2+b*x ∧
      (y/x)^2=t^2*u^2 ∧ y*(1-b/x^2)=t^2*u*w ∧
      conicPolar b (t^2) t 0 (-1) (t^2*u^2-a) 1 w=2*t*x := by
  let x := (t^2*u^2-a+t*w)/2
  have quad : x^2-(t^2*u^2-a)*x+b=0 := by
    unfold x
    linear_combination quartic/4
  have nx : x ≠ 0 := by rintro h; exact hb (by simpa [h] using quad)
  refine ⟨x,t*u*x,nx,?_,?_,?_,?_⟩
  · linear_combination -x*quad
  · field_simp
  · field_simp
    have dbl : 2*x=t^2*u^2-a+t*w := by unfold x; ring
    linear_combination t*u*x*dbl-t*u*quad
  · unfold conicPolar x
    ring


/-- In the quadratic splitting field the tangent twist specifies the squareclass
of an isogeny preimage, up to the fixed factor b*(X+t*Z). -/
theorem split_tangent_preimage_squareclass {F : Type*} [Field F] [CharZero F]
    (a b t u w X Y Z c s : F) (hb : b ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0)
    (sep : X+t*Z ≠ 0) (base : X^2=4*b*Y^2+t^2*Z^2)
    (quartic : t^2*w^2=t^4*u^4-2*a*t^2*u^2+(a^2-4*b))
    (ev : conicPolar b (t^2) X Y Z (t^2*u^2-a) 1 w=c*s^2) :
    ∃ x y k : F, x ≠ 0 ∧ y^2=x^3+a*x^2+b*x ∧
      (y/x)^2=t^2*u^2 ∧ y*(1-b/x^2)=t^2*u*w ∧ x=b*(X+t*Z)*c*k^2 := by
  obtain ⟨x,y,nx,curve,first,second,value⟩ := split_tangent_isogeny_preimage a b t u w hb quartic
  have offset : conicPolar b (t^2) X Y Z t 0 (-1)=t*(X+t*Z) := by unfold conicPolar; ring
  have changeTwist := tangent_change_twist b (t^2) X Y Z t 0 (-1) (t^2*u^2-a) 1 w c s
    (by unfold conicPolar; linear_combination base)
    (by unfold conicPolar; ring)
    (by unfold conicPolar; linear_combination -quartic)
    (by rw [offset]; exact mul_ne_zero ht sep) hc hs ev
  obtain ⟨k,hk⟩ := changeTwist
  rw [value,offset] at hk
  refine ⟨x,y,t*k,nx,curve,first,second,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:F) ≠ 0) ht)
  linear_combination hk


theorem split_tangent_zero_squareclass {F : Type*} [Field F] [CharZero F]
    (b t X Y Z P w c h : F) (hb : b ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) (nz : Z ≠ 0)
    (base : X^2=4*b*Y^2+t^2*Z^2)
    (ev : conicPolar b (t^2) X Y Z P 1 w=0)
    (cross : 0=Y*P-X*1) (quad : 4*b*h^2=2*c*(X*P-4*b*Y*1)) :
    ∃ q : F, (P+t*w)/2=b*(X+t*Z)*c*q^2 := by
  obtain ⟨k,p,one,d,sq⟩ := (tangent_lift_zero_fiber b (t^2) X Y Z P 1 c base hb
    (pow_ne_zero _ ht) nz).mp ⟨h,cross,quad⟩
  have W : w=k*Z := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) nz)
    unfold conicPolar at ev
    rw [p,one] at ev
    linear_combination -ev+k*base
  rw [p,W]
  refine ⟨d/(t*c),?_⟩
  have cert := (div_eq_iff (mul_ne_zero (by norm_num : (2:F) ≠ 0) hb)).mp sq
  field_simp
  linear_combination (X+t*Z)*cert


/-- The norm of the preimage label represents b, as required when conjugation
exchanges the two points of the isogeny fiber. -/
theorem split_tangent_label_norm {F : Type*} [Field F] (σ : F ≃+* F)
    (b t X Y Z c : F) (sb : σ b=b) (st : σ t= -t) (sX : σ X=X) (sZ : σ Z=Z)
    (sc : σ c=c) (base : X^2=4*b*Y^2+t^2*Z^2) :
    let d := b*(X+t*Z)*c
    d*σ d=b*(2*b*Y*c)^2 := by
  dsimp
  simp only [map_mul,map_add,sb,st,sX,sZ,sc]
  linear_combination b^2*c^2*base


/-- The square of a lift of quadratic conjugation acts on a preimage radical
by the same sign as conjugation on the square root of b. -/
theorem tangent_radical_conjugation_square {F : Type*} [Field F] (σ : F ≃+* F)
    (v B m : F) (nv : v ≠ 0) (nB : B ≠ 0) (sm : σ m=m)
    (norm : v^2*σ (v^2)=B^2*m^2) : σ (σ v)=(σ B/B)*v := by
  have sq : (v*σ v)^2=(B*m)^2 := by simpa only [map_pow,mul_pow] using norm
  have nm : m ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 (mul_ne_zero nv ((map_ne_zero σ).mpr nv))) (by simpa using sq)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
  · have mapped := congrArg σ pos
    simp only [map_mul,sm] at mapped
    field_simp
    apply mul_left_cancel₀ nm
    linear_combination v*mapped-(σ (σ v))*pos
  · have mapped := congrArg σ neg
    simp only [map_mul,map_neg,sm] at mapped
    field_simp
    apply mul_left_cancel₀ nm
    linear_combination (σ (σ v))*neg-v*mapped


/-- Choose a base point over the original field on which both denominators
of the tangent radical construction are nonzero, including for split r. -/
theorem tangent_basepoint_nonzero_yz {F : Type*} [Field F] [CharZero F]
    (b r x y z : F) (nb : b ≠ 0) (nr : r ≠ 0) (n : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (base : x^2=4*b*y^2+r*z^2) :
    ∃ X Y Z : F, Y ≠ 0 ∧ Z ≠ 0 ∧ X^2=4*b*Y^2+r*Z^2 := by
  obtain ⟨u,v,w,nw,eq⟩ := conic_basepoint_nonzero_z b r nb x y z n base
  by_cases h : v=0
  · subst v
    have norm : u^2=r*w^2 := by simpa using eq
    have nu : u ≠ 0 := fun hu => (mul_ne_zero nr (pow_ne_zero 2 nw)) (by simpa [hu] using norm.symm)
    have param (d : F) (nd : d ≠ 0) (ok : 1-4*b*d^2 ≠ 0) :
        ∃ X Y Z : F, Y ≠ 0 ∧ Z ≠ 0 ∧ X^2=4*b*Y^2+r*Z^2 := by
      refine ⟨u*(1+4*b*d^2),2*d*u,w*(1-4*b*d^2),
        mul_ne_zero (mul_ne_zero (by norm_num) nd) nu,mul_ne_zero nw ok,?_⟩
      linear_combination (1-4*b*d^2)^2*norm
    by_cases bad : 1-4*b=0
    · apply param 2 (by norm_num)
      intro zero
      have impossible : (3:F)=0 := by linear_combination 4*bad-zero
      norm_num at impossible
    · exact param 1 one_ne_zero (by simpa using bad)
  · exact ⟨u,v,w,h,nw,eq⟩

end DyadicDescent
#print axioms DyadicDescent.quartic_on_conic
#print axioms DyadicDescent.conic_tangent_product
#print axioms DyadicDescent.tangent_lift_quadrics
#print axioms DyadicDescent.tangent_lift_zero_fiber
#print axioms DyadicDescent.conic_basepoint_nonzero_z
#print axioms DyadicDescent.tangent_projection_defined
#print axioms DyadicDescent.tangent_quadrics_quartic_image
#print axioms DyadicDescent.tangent_change_twist
#print axioms DyadicDescent.tangent_lift_squareclass
#print axioms DyadicDescent.split_tangent_isogeny_preimage
#print axioms DyadicDescent.split_tangent_preimage_squareclass
#print axioms DyadicDescent.split_tangent_zero_squareclass
#print axioms DyadicDescent.split_tangent_label_norm
#print axioms DyadicDescent.tangent_radical_conjugation_square
#print axioms DyadicDescent.tangent_basepoint_nonzero_yz

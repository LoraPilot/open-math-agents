import TangentLocalTranslation

namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

/-- Evaluate the Galois action on the explicit affine local point.
The signs i and e record exchange of descent roots and of the preimage radical. -/
theorem local_affine_point_difference {F : Type*} [Field F] [CharZero F] (g : F ≃+* F)
    (a b B p k : F) (i e : Bool) (ga : g a=a) (nk : k ≠ 0)
    (gp : g p=if i then -p else p)
    (gk : g k=if i then (if e then B/k else -(B/k)) else (if e then -k else k))
    (rel : p^2=k^2+a+(B/k)^2) (nx : 2*k^2+a+2*p*k ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    let X := 2*k^2+a+2*p*k
    let Y := 2*k*X
    ∀ (h : E.Nonsingular X Y) (hg : E.Nonsingular (g X) (g Y))
      (hT : E.Nonsingular 0 0) (hU : E.Nonsingular (a+2*B) 0) (hV : E.Nonsingular (a-2*B) 0),
      Point.some (g X) (g Y) hg - Point.some X Y h =
        if i then (if e then Point.some (a-2*B) 0 hV else Point.some (a+2*B) 0 hU)
        else (if e then Point.some 0 0 hT else 0) := by
  intro E X Y h hg hT hU hV
  have imageX : g X=2*(g k)^2+a+2*(g p)*(g k) := by simp [X,ga,map_ofNat]
  have imageY : g Y=2*(g k)*(g X) := by simp [Y,map_ofNat]
  have kl : k*(B/k)=B := by field_simp
  cases i <;> cases e <;> simp only [if_true,if_false,Bool.false_eq_true] at gp gk ⊢
  · have gx : g X=X := by simpa [gp,gk,X] using imageX
    have gy : g Y=Y := by simpa [gx,gk,Y] using imageY
    have eq : Point.some (g X) (g Y) hg=Point.some X Y h := by simp only [gx,gy]
    rw [eq,sub_self]
  · have gx : g X=2*k^2+a-2*p*k := by rw [imageX,gp,gk]; ring
    have gy : g Y= -2*k*(2*k^2+a-2*p*k) := by rw [imageY,gx,gk]; ring
    revert hg
    rw [gx,gy]
    exact fun h' => local_fixed_translation a b p k nx h hT h'
  · have gx : g X=2*(B/k)^2+a+2*p*(B/k) := by rw [imageX,gp,gk]; ring
    have gy : g Y= -2*(B/k)*(2*(B/k)^2+a+2*p*(B/k)) := by rw [imageY,gx,gk]; ring
    revert hg
    rw [gx,gy]
    have eu : a+2*k*(B/k)=a+2*B := by linear_combination 2*kl
    intro h'
    simpa only [eu] using local_swap_translation a b p k (B/k) rel nk nx h (eu.symm ▸ hU) h'
  · let l := -(B/k)
    have gx : g X=2*l^2+a+2*p*l := by rw [imageX,gp,gk]; unfold l; ring
    have gy : g Y= -2*l*(2*l^2+a+2*p*l) := by rw [imageY,gx,gk]; unfold l; ring
    have rel' : p^2=k^2+a+l^2 := by simpa [l] using rel
    have eu : a+2*k*l=a-2*B := by unfold l; linear_combination -2*kl
    revert hg
    rw [gx,gy]
    intro h'
    simpa only [eu] using local_swap_translation a b p k l rel' nk nx h (eu.symm ▸ hV) h'

end DyadicDescent
#print axioms DyadicDescent.local_affine_point_difference

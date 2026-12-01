import AffineTangentCoboundary
import FixedTangentChart

/-! A regular affine chart supplies a principal witness for every automorphism fixing its data. -/

namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

theorem regular_chart_coboundary {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]
    (a b X Y Z c u w s h t B v : F)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (nm : 2*b*Y*c ≠ 0) (ns : s ≠ 0)
    (base : X^2=4*b*Y^2+t^2*Z^2) (Br : B^2=b) (vr : v^2=b*(X+t*Z)*c)
    (chart : AffineTangentChart a b (t^2) X Y Z c u w s h) :
    let E := descentModel (-2*a) (a^2-4*b)
    ∃ (x y : F) (hp : E.Nonsingular x y) (hT : E.Nonsingular 0 0) (hU : E.Nonsingular (a+2*B) 0),
      ∀ (g : F ≃ₐ[K] F) (hg : E.Nonsingular (g x) (g y)), g a=a → g b=b →
        g X=X → g Y=Y → g Z=Z → g c=c → g u=u → g w=w → g s=s → g (t^2)=t^2 →
        Point.some (g x) (g y) hg - Point.some x y hp =
          tangentGaloisCochain t (2*b*Y*c) B v (.some 0 0 hT) (.some (a+2*B) 0 hU) g := by
  intro E
  let P := (t*u)^2-a
  let L := fun q : F => (Y*(P+q*w)-(X+q*Z))/(s*(X+q*Z)*c)
  have pt : P^2=4*b+(t*w)^2 := by unfold P; linear_combination -chart.1
  have ev : conicPolar b (t^2) X Y Z P 1 w=c*s^2 := by simpa [P,mul_pow] using chart.2.1
  have nc : c ≠ 0 := by rintro rfl; simp at nm
  have ny : Y ≠ 0 := by rintro rfl; simp at nm
  have prod : (X+t*Z)*(X-t*Z)=4*b*Y^2 := by linear_combination base
  have nprod : (X+t*Z)*(X-t*Z) ≠ 0 := by rw [prod]; exact mul_ne_zero (mul_ne_zero (by norm_num) hb) (pow_ne_zero _ ny)
  have plus := left_ne_zero_of_mul nprod
  have minus := right_ne_zero_of_mul nprod
  have nB : B ≠ 0 := by rintro rfl; simp_all
  have nv : v ≠ 0 := fun H => (mul_ne_zero (mul_ne_zero hb plus) nc) (by simpa [H] using vr.symm)
  have pt' : P^2=4*b+t^2*w^2 := by simpa [mul_pow] using pt
  have norm := local_tangent_multiplier_norm b t X Y Z P w s c base pt' ev nm ns plus minus
  have rt := local_tangent_multiplier_root b t X Y Z P w s c v base pt' ev vr ns nc plus
  obtain ⟨hp,hT,hU,spec⟩ := affine_tangent_coboundary (K := K) a b t u (2*b*Y*c) B v L hb hd Br nm nB nv norm (t*w) pt (by linear_combination 2*rt)
  refine ⟨_,_,hp,hT,hU,?_⟩
  intro g hg ga gb gX gY gZ gc gu gw gs gt
  have gp : g P=P := by simp [P,mul_pow,gt,ga,gu]
  have signs := sq_eq_sq_iff_eq_or_eq_neg.mp (show (g t)^2=t^2 by rw [←map_pow,gt])
  apply spec g hg ga gu
  · rcases signs with e|e <;> simp [e]
  · simp [L,gY,gp,gw,gX,gZ,gs,gc]
  · split
    · rename_i sw
      have neg := signs.resolve_left (of_decide_eq_true sw)
      rw [vr,map_mul,map_mul,map_add,map_mul,gb,gX,neg,gZ,gc,Br]
      linear_combination b^2*c^2*base
    · rename_i sw
      have eq : g t=t := by simpa using sw
      simp [vr,gb,gX,eq,gZ,gc]

end DyadicDescent
#print axioms DyadicDescent.regular_chart_coboundary

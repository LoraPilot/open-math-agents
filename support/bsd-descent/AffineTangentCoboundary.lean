import AffineRadicalSigns
import TangentAffineAction
import TangentChartWitness
import TangentTwoTorsion
import TangentGaloisCochain

/-! Identify the affine tangent cochain with the displacement of its explicit point. -/

namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

theorem affine_tangent_coboundary {K F : Type*} [Field K] [Field F] [CharZero F] [Algebra K F]
    (a b t u m B v : F) (L : F → F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hB : B^2=b)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (norm : L t*L (-t)*m= -1)
    (w : F) (chart : ((t*u)^2-a)^2=4*b+w^2) (root : 2*(v*L t)^2=(t*u)^2-a+w) :
    let E := descentModel (-2*a) (a^2-4*b)
    let k := v*L t
    let X := 2*k^2+a+2*(t*u)*k
    ∃ (h : E.Nonsingular X (2*k*X)) (hT : E.Nonsingular 0 0) (hU : E.Nonsingular (a+2*B) 0),
      ∀ (g : F ≃ₐ[K] F) (hg : E.Nonsingular (g X) (g (2*k*X))),
        let i := decide (g t ≠ t)
        g a=a → g u=u → g t=(if i then -t else t) → g (L t)=L (g t) →
        (if i then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2) →
        Point.some (g X) (g (2*k*X)) hg - Point.some X (2*k*X) h =
          tangentGaloisCochain t m B v (.some 0 0 hT) (.some (a+2*B) 0 hU) g := by
  intro E k X
  obtain ⟨nk,rel,nx,h⟩ := affine_witness_of_chart_factor a b B (t*u) k w hb hd hB chart root
  obtain ⟨hT,hU,hV,_,_,swap⟩ := tangent_twotorsion_roots a b B hb hd hB
  refine ⟨h,hT,hU,?_⟩
  intro g hg i ga gu gt equiv rad
  let e := radicalMinus (tangentActionSign g.toRingEquiv m B v i)
  obtain ⟨gp,gk⟩ := affine_radical_signs g.toRingEquiv t u m B v L i nm nB nv gt gu equiv norm rad
  have diff := local_affine_point_difference g.toRingEquiv a b B (t*u) k i e ga nk gp gk rel nx h hg hT hU hV
  apply diff.trans
  change _ = (if e then Point.some 0 0 hT else 0) + (if i then Point.some (a+2*B) 0 hU else 0)
  cases i <;> cases e <;> simp [add_comm,←swap]

end DyadicDescent
#print axioms DyadicDescent.affine_tangent_coboundary

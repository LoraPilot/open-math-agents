import GeneralIsogenySha
import TangentTwoTorsion
import TangentGaloisCochain
import InhomogeneousLift

namespace DyadicDescent
open WeierstrassCurve Affine CategoryTheory
open scoped Classical

theorem tangent_geometric_sign_generators {K : Type} [Field K] [CharZero K] (a b : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (B : AlgebraicClosure K) (Br : B^2=algebraMap K _ b) :
    let E := descentModel (-2*a) (a^2-4*b)
    let A := algebraMap K (AlgebraicClosure K)
    ∃ (hT : (E.baseChange _).Nonsingular (0 : AlgebraicClosure K) 0)
      (hU : (E.baseChange _).Nonsingular (A a+2*B) 0),
      let T := Point.some 0 0 hT
      let U := Point.some (A a+2*B) 0 hU
      T+T=0 ∧ U+U=0 ∧ ∀ g : Field.absoluteGaloisGroup K,
        E.galoisRepresentation.ρ g T=T ∧ E.galoisRepresentation.ρ g U=
          U+(if radicalMinus (g.toAlgHom B/B) then T else 0) := by
  intro E A
  have bc : E.baseChange (AlgebraicClosure K)=descentModel (-2*A a) ((A a)^2-4*A b) := by
    ext <;> simp [E,A,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  have roots := tangent_twotorsion_roots (A a) (A b) B ((map_ne_zero A).mpr hb)
    (by simpa [A,map_ofNat] using (map_ne_zero A).mpr hd) Br
  rw [←bc] at roots
  obtain ⟨hT,hU,hV,twoT,twoU,swap⟩ := roots
  refine ⟨hT,hU,twoT,twoU,?_⟩
  intro g
  change Point.map (W' := E) g.toAlgHom (.some 0 0 hT)=_ ∧
    Point.map (W' := E) g.toAlgHom (.some (A a+2*B) 0 hU)=_
  have nb : B ≠ 0 := fun h => ((map_ne_zero A).mpr hb) (by simpa [h] using Br.symm)
  have sign : g.toAlgHom B=B ∨ g.toAlgHom B= -B := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,Br,g.toAlgHom.commutes]
  constructor
  · rw [Point.map_some]; congr 1 <;> exact map_zero _
  · rw [Point.map_some]
    rcases sign with pos|neg
    · norm_num [radicalMinus,pos,nb,map_ofNat,A]
    · simp [radicalMinus,neg,nb,swap,Point.some.injEq,map_ofNat,A,sub_eq_add_neg]

open TopRep ContRepresentation ContinuousCohomology

/-- The tangent radicals define a degree-one cocycle in the isogenous elliptic curve's representation. -/
theorem tangent_isogenous_cocycle {K : Type} [Field K] [CharZero K] (a b r X Y Z c : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t B v : AlgebraicClosure K)
    (nt : t ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (tr : t^2=algebraMap K _ r)
    (Br : B^2=algebraMap K _ b)
    (vr : v^2=algebraMap K _ b*(algebraMap K _ X+t*algebraMap K _ Z)*algebraMap K _ c)
    (base : X^2=4*b*Y^2+r*Z^2) (nm : 2*b*Y*c ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    let A := algebraMap K (AlgebraicClosure K)
    ∃ (hT : (E.baseChange _).Nonsingular (0 : AlgebraicClosure K) 0)
      (hU : (E.baseChange _).Nonsingular (A a+2*B) 0)
      (z : cocycles E.galoisRepresentation 1),
      ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g=
        tangentGaloisCochain t (A (2*b*Y*c)) B v (.some 0 0 hT) (.some (A a+2*B) 0 hU) g := by
  intro E A
  obtain ⟨hT,hU,twoT,twoU,action⟩ := tangent_geometric_sign_generators a b hb hd B Br
  let T : E.galoisRepresentation := .some 0 0 hT
  let U : E.galoisRepresentation := .some (A a+2*B) 0 hU
  let ρ := fun g : Field.absoluteGaloisGroup K => (E.galoisRepresentation.ρ g).toLinearMap.toAddMonoidHom
  let f := tangentGaloisCochain (K := K) t (A (2*b*Y*c)) B v T U
  let _ : IsTopologicalGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  refine ⟨hT,hU,?_⟩
  apply DescentPrincipal.exists_inhom E.galoisRepresentation f
  · exact tangentGaloisCochain_continuous _ _ _ _ T U
  · exact tangentGaloisCochain_mul ρ T U twoT twoU r b X Y Z c t B v nt nB nv tr Br vr base nm
      (fun g => (action g).1) (fun g => (action g).2)

end DyadicDescent
#print axioms DyadicDescent.tangent_isogenous_cocycle

import SplitTowerCharacters
import GeneralRestrictionQuartic

/-! Transport the principal witness for a pair of global quadratic characters
to the algebraic closure of the completion. -/
namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology CategoryTheory
open scoped Classical

theorem local_split_character_witness {K V : Type} [Field K] [CharZero K] [Field V]
    [CharZero V] [Algebra K V] (E : Affine K) (t q : AlgebraicClosure K)
    (U T : (E.baseChange (AlgebraicClosure K)).Point) (z : cocycles E.galoisRepresentation 1)
    (hz : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
      (if g.toAlgHom t=t then 0 else U)+(if g.toAlgHom q=q then 0 else T))
    (res : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π _ 1 z)=0) :
    ∃ (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V) (P : (E.baseChange (AlgebraicClosure V)).Point),
      ∀ g : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V,
        Point.map (W' := E) (g.restrictScalars K).toAlgHom P-P =
          (if g (j t)=j t then 0 else Point.map (W' := E) j U)+
          (if g (j q)=j q then 0 else Point.map (W' := E) j T) := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
  obtain ⟨(P : (E.baseChange (AlgebraicClosure K)).Point),hP⟩ := DescentPrincipal.inhom_of_map_eq_zero φ z res
  obtain ⟨j0,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K V)
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := ⟨j0,hj⟩
  refine ⟨j,Point.map (W' := E) j P,fun g => ?_⟩
  have eqm : j.comp (φ g).toAlgHom=(g.restrictScalars K).toAlgHom.comp j := AlgHom.ext (comm g)
  have fix (v : AlgebraicClosure K) : (φ g).toAlgHom v=v ↔ g (j v)=j v := by
    rw [←show j ((φ g).toAlgHom v)=g (j v) from comm g v]
    exact j.injective.eq_iff.symm
  have h := congrArg (Point.map (W' := E) j) ((hP g).symm.trans (hz (φ g)))
  change Point.map j (Point.map (W' := E) (φ g).toAlgHom P-P)=_ at h
  simp only [map_sub,map_add,apply_ite,map_zero,fix] at h
  have eq : Point.map (W' := E) j (Point.map (W' := E) (φ g).toAlgHom P)=
      Point.map (W' := E) (g.restrictScalars K).toAlgHom (Point.map (W' := E) j P) := by
    erw [Point.map_map,Point.map_map,eqm]
  rw [eq] at h
  by_cases fixed : g (j q)=j q <;> simpa [fixed] using h

end DyadicDescent
#print axioms DyadicDescent.local_split_character_witness

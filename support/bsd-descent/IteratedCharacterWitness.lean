import ProjectiveWitnessDescent

/-! Local character witnesses on the iterated base change of the global curve. -/
namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber CategoryTheory ContinuousCohomology
open scoped Classical

theorem iterated_character_witness {K V : Type} [Field K] [CharZero K] [Field V]
    [CharZero V] [Algebra K V] (E : Affine K) (t q : AlgebraicClosure K)
    (U T : (E.baseChange (AlgebraicClosure K)).Point) (z : cocycles E.galoisRepresentation 1)
    (hz : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
      (if g.toAlgHom t=t then 0 else U)+(if g.toAlgHom q=q then 0 else T))
    (res : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π _ 1 z)=0) :
    let L := AlgebraicClosure V
    ∃ (j : AlgebraicClosure K →ₐ[K] L) (eq : E.baseChange L=(E.baseChange V).baseChange L)
      (P : ((E.baseChange V).baseChange L).Point), ∀ g : L ≃ₐ[V] L,
        Point.map (W' := E.baseChange V) g.toAlgHom P-P =
          (if g (j t)=j t then 0 else castPoints eq (Point.map (W' := E) j U))+
          (if g (j q)=j q then 0 else castPoints eq (Point.map (W' := E) j T)) := by
  intro L
  obtain ⟨j,P,hP⟩ := local_split_character_witness E t q U T z hz res
  have eq : E.baseChange L=(E.baseChange V).baseChange L :=
    (congrArg E.map (IsScalarTower.algebraMap_eq K V L)).trans
      (WeierstrassCurve.map_map E (algebraMap K V) (algebraMap V L)).symm
  refine ⟨j,eq,castPoints eq P,fun g => ?_⟩
  have comm (Q : (E.baseChange L).Point) :
      castPoints eq (Point.map (W' := E) (g.restrictScalars K).toAlgHom Q)=
      Point.map (W' := E.baseChange V) g.toAlgHom (castPoints eq Q) := by
    cases Q with
    | zero => change castPoints eq (Point.map (W' := E) (g.restrictScalars K).toAlgHom 0)=Point.map (W' := E.baseChange V) g.toAlgHom (castPoints eq 0); simp only [map_zero]
    | some x y h => simp only [Point.map_some,cast_some]; rfl
  have h := congrArg (castPoints eq) (hP g)
  rw [map_sub,map_add,comm] at h
  by_cases ht : g (j t)=j t <;> by_cases hq : g (j q)=j q <;> simpa [ht,hq] using h

end DyadicDescent
#print axioms DyadicDescent.iterated_character_witness

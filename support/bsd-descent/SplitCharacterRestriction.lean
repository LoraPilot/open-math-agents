import SplitTowerCharacters
import GeneralRestrictionQuartic
import SplitTangentChart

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

/-- A fixed principal witness for the two-character cocycle is exactly the
case in which the fixed twist has a point at infinity. -/
theorem split_character_fixed_iff_infinity {K L M : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] [AddCommGroup M] (r d : K) (nr : r ≠ 0) (nd : d ≠ 0)
    (t q : L) (tr : t^2=algebraMap K L r) (qd : q^2=algebraMap K L d)
    (U T : M) (nu : U ≠ 0) (nt : T ≠ 0) (distinct : U ≠ T) (two : T+T=0)
    (P : M) (act : (L ≃ₐ[K] L) → M → M)
    (H : ∀ g : L ≃ₐ[K] L, act g P-P =
      (if g t=t then 0 else U)+(if g q=q then 0 else T)) :
    (∀ g, act g P=P) ↔ ∃ u x y : K, u ≠ 0 ∧ r*u^2=d*x^2 ∧ r*u^2=r*d*y^2 := by
  rw [split_quadrics_infinity_iff r d nr nd]
  have square (k : K) (v : L) (root : v^2=algebraMap K L k) :
      (∀ g : L ≃ₐ[K] L, g v=v) ↔ IsSquare k := by
    constructor
    · intro fixed
      obtain ⟨z,hz⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed v).mpr fixed
      exact ⟨z,(algebraMap K L).injective (by rw [map_mul,hz,←root,pow_two])⟩
    · rintro ⟨z,hz⟩
      have eq : v^2=(algebraMap K L z)^2 := by rw [root,hz,map_mul,pow_two]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;>
        intro g <;> simp [e,g.commutes]
  rw [←square r t tr,←square d q qd]
  constructor
  · intro fixed
    have both (g : L ≃ₐ[K] L) : g t=t ∧ g q=q := by
      have eq := H g
      rw [fixed,sub_self] at eq
      by_cases ht : g t=t
      · refine ⟨ht,?_⟩
        by_contra hq
        exact nt (by simpa [ht,hq] using eq.symm)
      · by_cases hq : g q=q
        · exact False.elim (nu (by simpa [ht,hq] using eq.symm))
        · have sum : U+T=0 := by simpa [ht,hq] using eq.symm
          exact False.elim (distinct (add_right_cancel (sum.trans two.symm)))
    exact ⟨fun g => (both g).1,fun g => (both g).2⟩
  · rintro ⟨ft,fq⟩ g
    exact sub_eq_zero.mp (by simpa [ft g,fq g] using H g)

end DyadicDescent
#print axioms DyadicDescent.local_split_character_witness
#print axioms DyadicDescent.split_character_fixed_iff_infinity

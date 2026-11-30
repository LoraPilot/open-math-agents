import SingleLocalCutoff
import LocalDecomposition

/-! Finite splitting on a decomposition subgroup for one locally trivial cocycle. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

theorem single_local_decomposition_cutoff (E : Affine ℚ) [E.IsElliptic] (V : Type)
    [Field V] [Algebra ℚ V]
    (U : AddSubgroup (E.baseChange V).Point) [U.FiniteIndex]
    (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (d : locallyTrivialCocycles E) (locality : locallyTrivial E d.val V)
    (n : ℕ) (tors : ∀ g, (2^n : ℕ) • d.val g=0)
    (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (compat : ∀ x, τ (j x)=j (σ x))
    (fixT : ∀ (P : E.galoisRepresentation), (2^(n+U.index.factorization 2) : ℕ) • P=0 →
      E.galoisRepresentation.ρ σ P=P) :
    d.val σ=0 := by
  let f := Affine.Point.map (W' := E) j
  let i := IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)
  let act := Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
  have fj : Function.Injective f := Affine.Point.map_injective j
  have commute : (τ.restrictScalars ℚ).toAlgHom.comp j = j.comp σ.toAlgHom := AlgHom.ext compat
  have fixed (T : (E.baseChange (AlgebraicClosure V)).Point) (hT : (2^(n+U.index.factorization 2) : ℕ) • T=0) :
      act T=T := by
    obtain ⟨P,rfl⟩ := dyadic_torsion_in_range E j _ T hT
    have hP : (2^(n+U.index.factorization 2) : ℕ) • P=0 := fj (by rw [map_nsmul,map_zero]; exact hT)
    change Affine.Point.map _ (Affine.Point.map j P)=Affine.Point.map j P
    rw [Affine.Point.map_map,commute,← Affine.Point.map_map]
    exact congrArg f (fixT P hP)
  have rat (P : (E.baseChange V).Point) : act (Affine.Point.map i P)=Affine.Point.map i P := by
    change Affine.Point.map _ (Affine.Point.map i P)=_
    rw [Affine.Point.map_map]
    exact congrArg (fun h => Affine.Point.map (W' := E) h P)
      (AlgHom.ext (fun x => τ.commutes x))
  obtain ⟨Q,P,hP,h⟩ := local_kummer_point d tors locality j
  have vanish := local_division_finite_cutoff act (Affine.Point.map i) rat U half n Q P hP.symm fixed
  exact fj (((h τ σ compat).trans (sub_eq_zero.mpr vanish)).trans (map_zero f).symm)

end DyadicDescent
#print axioms DyadicDescent.single_local_decomposition_cutoff

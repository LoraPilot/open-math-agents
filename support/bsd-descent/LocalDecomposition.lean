import LocalTowerSplitting
import LocalTorsionLift

/-! Splitting on decomposition groups over the full dyadic torsion field.
The local finite-index divisibility input is left explicit. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

/-- Mattuck's finite-index additive chart supplies the halving input at an
odd prime. The existence of the chart is separate from this algebraic step. -/
theorem half_of_odd_padic_chart {p : ℕ} [hp : Fact p.Prime] (odd : p≠2)
    {U : Type*} [AddCommGroup U] (e : U ≃+ ℤ_[p]) (P : U) :
    ∃ Q : U, (2 : ℕ) • Q=P := by
  have cop : p.Coprime 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr odd
  have unit : IsUnit (2 : ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff (n := 2) |>.mpr cop)
  obtain ⟨u,hu⟩ := unit
  refine ⟨e.symm ((↑u⁻¹ : ℤ_[p])*e P),e.injective ?_⟩
  rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul]
  change (2 : ℤ_[p]) * _=_
  rw [← hu,← mul_assoc,Units.mul_inv,one_mul]

theorem local_decomposition_finite_cutoff (E : Affine ℚ) [E.IsElliptic] (V : Type)
    [Field V] [Algebra ℚ V]
    (U : AddSubgroup (E.baseChange V).Point) [U.FiniteIndex]
    (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (d : ℕ → locallyTrivialCocycles E)
    (locality : ∀ n, locallyTrivial E (d n).val V)
    (tors : ∀ n g, (2^(n+1) : ℕ) • (d n).val g=0)
    (step : ∀ n g, (2 : ℕ) • (d (n+1)).val g=(d n).val g)
    (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (compat : ∀ x, τ (j x)=j (σ x))
    (level : ℕ) (fixT : ∀ (P : E.galoisRepresentation), (2^(level+U.index.factorization 2+1) : ℕ) • P=0 →
      E.galoisRepresentation.ρ σ P=P) :
    (d level).val σ=0 := by
  let f := Affine.Point.map (W' := E) j
  let i := IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)
  let act := Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
  have fj : Function.Injective f := Affine.Point.map_injective j
  have commute : (τ.restrictScalars ℚ).toAlgHom.comp j = j.comp σ.toAlgHom := AlgHom.ext compat
  have fixed (T : (E.baseChange (AlgebraicClosure V)).Point) (hT : (2^(level+U.index.factorization 2+1) : ℕ) • T=0) :
      act T=T := by
    obtain ⟨P,rfl⟩ := dyadic_torsion_in_range E j _ T hT
    have hP : (2^(level+U.index.factorization 2+1) : ℕ) • P=0 := fj (by rw [map_nsmul,map_zero]; exact hT)
    change Affine.Point.map _ (Affine.Point.map j P)=Affine.Point.map j P
    rw [Affine.Point.map_map,commute,← Affine.Point.map_map]
    exact congrArg f (fixT P hP)
  have rat (P : (E.baseChange V).Point) : act (Affine.Point.map i P)=Affine.Point.map i P := by
    change Affine.Point.map _ (Affine.Point.map i P)=_
    rw [Affine.Point.map_map]
    exact congrArg (fun h => Affine.Point.map (W' := E) h P)
      (AlgHom.ext (fun x => τ.commutes x))
  have vanish := local_tower_finite_cutoff act (Affine.Point.map i) rat U half
    (fun n => f ((d n).val σ)) (fun n => (map_nsmul f 2 _).symm.trans (congrArg f (step n σ)))
    (fun n => by
      obtain ⟨P,R,hR,h⟩ := local_kummer_point (d n) (tors n) (locality n) j
      exact ⟨P,⟨R,hR⟩,h τ σ compat⟩) level fixed
  exact fj (vanish.trans (map_zero f).symm)

theorem local_decomposition_vanishes (E : Affine ℚ) [E.IsElliptic] (V : Type)
    [Field V] [Algebra ℚ V]
    (U : AddSubgroup (E.baseChange V).Point) [U.FiniteIndex]
    (half : ∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (d : ℕ → locallyTrivialCocycles E)
    (locality : ∀ n, locallyTrivial E (d n).val V)
    (tors : ∀ n g, (2^(n+1) : ℕ) • (d n).val g=0)
    (step : ∀ n g, (2 : ℕ) • (d (n+1)).val g=(d n).val g)
    (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (compat : ∀ x, τ (j x)=j (σ x))
    (fixT : ∀ n (P : E.galoisRepresentation), (2^(n+1) : ℕ) • P=0 →
      E.galoisRepresentation.ρ σ P=P) :
    ∀ n, (d n).val σ=0 := by
  exact fun n => local_decomposition_finite_cutoff E V U half j d locality tors step τ σ compat n (fixT _)

/-- For a registered Sha tower the same strictly compatible representatives
split simultaneously at every finite place carrying the local subgroup input. -/
theorem sha_tower_local_splitting (E : Affine ℚ) [E.IsElliptic]
    (s : ℕ → E.tateShafarevich) (bot : 2 • s 0=0) (step : ∀ n, 2 • s (n+1)=s n) :
    ∃ z : ℕ → ContinuousCohomology.cocycles E.galoisRepresentation 1,
      (∀ n, ContinuousCohomology.π _ 1 (z n)=(s n).val) ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      let V := v.adicCompletion ℚ
      ∀ (U : AddSubgroup (E.baseChange V).Point) [U.FiniteIndex],
      (∀ P : U, ∃ Q : U, (2 : ℕ) • Q=P) →
      ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
        (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
        (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      (∀ x, τ (j x)=j (σ x)) →
      (∀ m (P : E.galoisRepresentation), (2^(m+1) : ℕ) • P=0 → E.galoisRepresentation.ρ σ P=P) →
      ∀ n, DescentPrincipal.inhom _ (z n) σ=0 := by
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s bot step
  refine ⟨z,rep,?_⟩
  intro v V U inst half j τ σ equiv fixT
  let d (n : ℕ) := ShaBridge.toCocycle E (z n)
    (by change ContinuousCohomology.π _ 1 (z n) ∈ _; rw [rep]; exact (s n).property)
  exact local_decomposition_vanishes E (v.adicCompletion ℚ) U half j d
    (fun n => (d n).property.2.2.2 v) tors compat τ σ equiv fixT

end DyadicDescent
#print axioms DyadicDescent.local_decomposition_vanishes
#print axioms DyadicDescent.half_of_odd_padic_chart
#print axioms DyadicDescent.sha_tower_local_splitting
#print axioms DyadicDescent.local_decomposition_finite_cutoff

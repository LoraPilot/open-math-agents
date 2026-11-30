import DyadicLocalCorrection

/-! Simultaneous matching on the local decomposition subgroup at 2 by a
global rational Kummer correction, for curves supplied with a nontorsion point. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch OMA.S_wp_birch_and_swinnerton_dyer_conjecture
open scoped Classical

theorem match_dyadic_decomposition (E : Affine ℚ) [E.IsElliptic] (V : Type)
    [Field V] [Algebra ℚ V] (U : AddSubgroup (E.baseChange V).Point) [U.FiniteIndex]
    (chart : U ≃+ ℤ_[2]) (P : E.galoisRepresentation) (R₀ : (E.baseChange V).Point)
    (infinite : addOrderOf R₀=0) (global : ∀ g, E.galoisRepresentation.ρ g P=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (base : Affine.Point.map j P=Affine.Point.map (IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)) R₀) :
    ∃ D : ℕ, D≠0 ∧ ∀ (n : ℕ) (d : locallyTrivialCocycles E),
      (∀ g, (2^(n+1) : ℕ) • d.val g=0) → locallyTrivial E d.val V →
      ∃ Q : E.galoisRepresentation,
      (∀ g, E.galoisRepresentation.ρ g ((2^(n+1) : ℕ) • Q)=(2^(n+1) : ℕ) • Q) ∧
      ∀ (τ : AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V)
        (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      (∀ x, τ (j x)=j (σ x)) →
      (∀ T : E.galoisRepresentation, (2^(n+1) : ℕ) • T=0 → E.galoisRepresentation.ρ σ T=T) →
      D • d.val σ=E.galoisRepresentation.ρ σ Q-Q := by
  let f := Affine.Point.map (W' := E) j
  let i := IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)
  let b := Affine.Point.map (W' := E) i
  obtain ⟨D,nz,matchR⟩ := dyadic_correction_on_torsion_field b U chart R₀ infinite
  have divide (m : ℕ) : ∃ H : E.galoisRepresentation, (2^m : ℕ) • H=P := by
    induction m with
    | zero => exact ⟨P,by simp⟩
    | succ m ih =>
      obtain ⟨T,hT⟩ := ih
      obtain ⟨H,hH⟩ := geometric_half E T
      exact ⟨H,by rw [pow_succ,mul_smul,two_nsmul,hH,hT]⟩
  refine ⟨D,nz,fun n d tors loc => ?_⟩
  obtain ⟨A,R,hR,hd⟩ := local_kummer_point d tors loc j
  obtain ⟨k,hk⟩ := matchR (n+1) R
  obtain ⟨H,hH⟩ := divide (n+1)
  refine ⟨k • H,fun g => ?_,fun τ σ comp fix => ?_⟩
  · rw [smul_comm (2^(n+1)) k,hH,map_nsmul,global]
  · let act := Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
    have comm : (τ.restrictScalars ℚ).toAlgHom.comp j=j.comp σ.toAlgHom := AlgHom.ext comp
    have equiv (T : E.galoisRepresentation) : act (f T)=f (E.galoisRepresentation.ρ σ T) := by
      change Affine.Point.map _ (Affine.Point.map j T)=Affine.Point.map j (Affine.Point.map _ T)
      erw [Affine.Point.map_map,Affine.Point.map_map,comm]; rfl
    have rat (T : (E.baseChange V).Point) : act (b T)=b T := by
      change Affine.Point.map _ (Affine.Point.map i T)=_
      rw [Affine.Point.map_map]
      exact congrArg (fun h => Affine.Point.map (W' := E) h T) (AlgHom.ext (fun x => τ.commutes x))
    have fixA (T : (E.baseChange (AlgebraicClosure V)).Point) (hT : (2^(n+1) : ℕ) • T=0) : act T=T := by
      obtain ⟨T,rfl⟩ := dyadic_torsion_in_range E j _ T hT
      have ht : (2^(n+1) : ℕ) • T=0 := Affine.Point.map_injective j
        ((map_nsmul f _ T).trans (hT.trans (map_zero f).symm))
      exact (equiv T).trans (congrArg f (fix T ht))
    have h := hk A (f H) hR.symm ((map_nsmul f _ H).symm.trans ((congrArg f hH).trans base))
      act rat fixA
    apply Affine.Point.map_injective j
    change f (D • d.val σ)=f (E.galoisRepresentation.ρ σ (k • H)-k • H)
    erw [map_nsmul f D,hd τ σ comp,map_nsmul, map_sub f,map_nsmul f,map_nsmul f,← equiv]
    simpa only [nsmul_sub,map_sub] using h

end DyadicDescent
#print axioms DyadicDescent.match_dyadic_decomposition

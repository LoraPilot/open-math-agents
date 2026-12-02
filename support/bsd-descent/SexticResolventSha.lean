import CubicResolvent
import CubicShaTransport

/-! Apply cubic trace to Sha over a sextic closure using the quadratic resolvent. -/
namespace DyadicDescent
open WeierstrassCurve CategoryTheory TopRep ContinuousCohomology

theorem sextic_resolvent_sha_growth (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (L : IntermediateField ℚ K) (hc : Module.finrank ℚ L = 3)
    (hn : ¬ L.fixingSubgroup.Normal) (hs : Module.finrank ℚ K = 6) :
    ∃ (Q : IntermediateField ℚ K) (σ : K ≃ₐ[Q] K),
      Module.finrank ℚ Q = 2 ∧ σ ≠ 1 ∧
      let D := E.baseChange K
      let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, 2 • S (n+1) = S n) →
        (∃ U : ℕ → D.tateShafarevich, U 0 ≠ 0 ∧ 2 • U 0 = 0 ∧
          (∀ n, 2 • U (n+1) = U n) ∧ ∀ n, T (U n) = U n) ∨
        (∀ i : ℕ, let d := 2^(i+1)
          Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich // d • x = 0})) := by
  obtain ⟨Q,two,three,gal,_⟩ := BSDDescent.sextic_cyclic_over_resolvent L hc hn hs
  letI : IsGalois Q K := gal
  have card := (IsGalois.card_aut_eq_finrank Q K).trans three
  obtain trivial | nontrivial := subsingleton_or_nontrivial (K ≃ₐ[Q] K)
  · have one : Nat.card (K ≃ₐ[Q] K) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨trivial,⟨1⟩⟩
    omega
  obtain ⟨σ,ne⟩ := exists_ne (1 : K ≃ₐ[Q] K)
  have cube : σ^3 = 1 := card ▸ pow_card_eq_one' (x := σ)
  exact ⟨Q,σ,two,ne,cubic_sha_tower_growth E (σ.restrictScalars ℚ)
    (fun x => congrArg (fun f : K ≃ₐ[Q] K => f x) cube)⟩

end DyadicDescent
#print axioms DyadicDescent.sextic_resolvent_sha_growth

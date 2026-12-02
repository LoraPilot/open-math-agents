import CubicFixedTowerDescent
import CubicTowerGrowth

namespace DyadicDescent
open WeierstrassCurve

theorem cubic_tower_rational_or_rank_two (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (e : AlgebraicClosure ℚ ≃ₐ[L] AlgebraicClosure L)
    (σ : L ≃ₐ[ℚ] L) (nonid : σ ≠ 1) (period : ∀ x, σ (σ (σ x)) = x)
    [DistribMulAction (Field.absoluteGaloisGroup ℚ) E.galoisRepresentation]
    [ContinuousSMul (Field.absoluteGaloisGroup ℚ) E.galoisRepresentation]
    (act : ∀ (g : Field.absoluteGaloisGroup ℚ) (P : E.galoisRepresentation), g • P = E.galoisRepresentation.ρ g P) :
    let D := E.baseChange L
    ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∀ i : ℕ, let d := 2^(i+1)
               Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich //
                 d • x = 0 ∧ ∀ k : ℕ, ∃ y : D.tateShafarevich, (2^k : ℕ) • y = x}) := by
  intro D S nz two halves
  obtain ⟨T,periodT,descend⟩ := cubic_fixed_tower_descent E L degree e σ nonid period act
  obtain ⟨U,un,ut,step,fixed | trace⟩ :=
    cubic_trace_tower T periodT S nz two (fun n => (halves n).symm)
  · exact Or.inl (descend U un ut (fun n => (step n).symm) (fixed 0))
  · exact Or.inr fun i => cubic_tower_deep_embedding T periodT U un ut step (trace 0) i

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_rational_or_rank_two

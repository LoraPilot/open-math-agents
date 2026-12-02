import ZeroJSixSha
import CubicTowerAlternative

/-! A tower on the parameter-six curve over a cyclic cubic field forces
quadratic growth in the Sha layers at every dyadic level. -/
namespace DyadicDescent

theorem zero_j_six_cubic_layer_bound
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3) :
    let E := descentModel (18:ℚ) 108
    let A := (E.baseChange L).tateShafarevich
    ∀ S : ℕ → A, S 0 ≠ 0 → 2 • S 0 = 0 → (∀ n, S n = 2 • S (n+1)) →
      ∀ n : ℕ, let d := 2^(n+1)
               ∀ k : ℕ, let H := {x : A // d • x = 0 ∧ ∃ y : A, (2^k : ℕ) • y = x}
                        Finite H → d^2 ≤ Nat.card H := by
  intro E A S nz bottom halves
  obtain rational | growth := cubic_tower_rational_or_rank_two E L degree S nz bottom halves
  · obtain ⟨R,nonzero,two,_⟩ := rational
    exact (nonzero (zero_j_six_sha_two (R 0) two)).elim
  intro n d k H finite
  obtain ⟨e⟩ := growth n
  let f : Fin d × Fin d → H := fun u => ⟨(e u).val,(e u).property.1,(e u).property.2 k⟩
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext (congrArg (fun z : H => z.val) h))
  simpa [pow_two] using Nat.card_le_card_of_injective f inj

end DyadicDescent
#print axioms DyadicDescent.zero_j_six_cubic_layer_bound

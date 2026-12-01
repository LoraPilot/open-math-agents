import OddDivisionIntermediateField
import OddFieldShaRestriction

namespace DyadicDescent
open WeierstrassCurve Polynomial

/-- A single field chosen from the curve supplies the two-division root and
detects every nonzero dyadic Sha class, simultaneously at all depths. -/
theorem division_field_detects_dyadic_sha (E : Affine ℚ) :
    ∃ L : IntermediateField ℚ (AlgebraicClosure ℚ),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      (∃ x : L, aeval x E.Ψ₂Sq = 0) ∧
      ∀ (c : selmerCocycles E) (n : ℕ),
        (2^n : ℕ) • cocycleProjection E c = 0 → cocycleProjection E c ≠ 0 →
        ¬ ∃ Q : E.galoisRepresentation, ∀ g ∈ L.fixingSubgroup,
          c.val g = E.galoisRepresentation.ρ g Q - Q := by
  obtain ⟨L,degree,root⟩ := odd_two_division_intermediate_field E
  refine ⟨L,degree,root,fun c n => nonprincipal_over_odd_field E c L ?_ n⟩
  have odd_degree (d : ℕ) (hd : d = 1 ∨ d = 3) : ¬ 2 ∣ d := by
    rcases hd with rfl|rfl <;> decide
  exact odd_degree _ degree

end DyadicDescent
#print axioms DyadicDescent.division_field_detects_dyadic_sha

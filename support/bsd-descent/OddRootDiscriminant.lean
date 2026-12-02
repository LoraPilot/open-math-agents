import ExceptionalDualModel

/-! The dual descent coefficient has the rational discriminant squareclass
over either field degree of the registered tower problem. -/
namespace DyadicDescent
open WeierstrassCurve Polynomial

theorem odd_root_discriminant_square (E : Affine ℚ) [E.IsElliptic]
    (L : Type*) [Field L] [NumberField L]
    (degree : Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3)
    (r : L) (root : aeval r (E.baseChange L).Ψ₂Sq = 0) :
    let a := 3*r + (E.baseChange L).b₂/4
    let b := 3*r^2 + (E.baseChange L).b₂*r/2 + (E.baseChange L).b₄/2
    IsSquare (a^2-4*b) ↔ IsSquare E.Δ := by
  intro a b
  let : (E.baseChange L).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ L)).IsElliptic
  have hb : b ≠ 0 := (division_root_model_nondegenerate _ r root).1
  have model : (descentModel a b).Δ = 16*b^2*(a^2-4*b) := by
    simp [descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    ring
  have eq : algebraMap ℚ L E.Δ = 16*b^2*(a^2-4*b) := by
    rw [← model, ← division_root_variable_change (E.baseChange L) r root,variableChange_Δ]
    simp [baseChange,map_Δ]
  constructor
  · rintro ⟨x,hx⟩
    have hh : algebraMap ℚ L E.Δ = (4*b*x)^2 := by rw [eq,hx]; ring
    have norm := congrArg (Algebra.norm ℚ) hh
    rw [Algebra.norm_algebraMap,map_pow] at norm
    rcases degree with h | h <;> rw [h] at norm
    · exact ⟨_,by simpa [pow_two] using norm⟩
    · refine ⟨Algebra.norm ℚ (4*b*x)/E.Δ,?_⟩
      field_simp [E.isUnit_Δ.ne_zero]
      linear_combination norm
  · rintro ⟨x,hx⟩
    rw [hx,map_mul] at eq
    refine ⟨algebraMap ℚ L x/(4*b),?_⟩
    field_simp [hb]
    linear_combination -eq

end DyadicDescent
#print axioms DyadicDescent.odd_root_discriminant_square

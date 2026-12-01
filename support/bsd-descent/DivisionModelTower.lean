import DivisionFieldModel
import OddShaDetection
import NumberFieldVariableChange

/-! Transfer a compatible rational Sha tower to the root-field descent model. -/

namespace DyadicDescent
open WeierstrassCurve

theorem division_model_tower (E : Affine ℚ) [E.IsElliptic] (S : ℕ → E.tateShafarevich)
    (half : ∀ n, 2 • S (n+1) = S n) (m : ℕ) (tors : (2^m : ℕ) • S 0 = 0)
    (nz : S 0 ≠ 0) :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      ∃ (C : VariableChange L) (a b : L), C • E.baseChange L = descentModel a b ∧
        b ≠ 0 ∧ a^2-4*b ≠ 0 ∧ ∃ T : ℕ → (descentModel a b).tateShafarevich,
          (∀ n, 2 • T (n+1) = T n) ∧ (2^m : ℕ) • T 0 = 0 ∧ T 0 ≠ 0 := by
  obtain ⟨L,degree,C,a,b,model,hb,hd⟩ := odd_division_field_model E
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  have : NumberField L := ⟨⟩
  have : (E.baseChange L).IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  obtain ⟨f,inj⟩ := BSDRootTransport.sha_embedding_of_variable_change (E.baseChange L) C
  let g := f.comp (numberFieldShaRestriction E L)
  refine ⟨L,inferInstance,degree,C,a,b,model,hb,hd,?_⟩
  rw [←model]
  refine ⟨fun n => g (S n),fun n => (map_nsmul g _ _).symm.trans (congrArg g (half n)),?_,?_⟩
  · rw [←map_nsmul,tors,map_zero]
  · intro h
    apply odd_sha_restriction_ne_zero E L (by omega) m _ tors nz
    apply inj
    exact h.trans (map_zero f).symm

end DyadicDescent
#print axioms DyadicDescent.division_model_tower

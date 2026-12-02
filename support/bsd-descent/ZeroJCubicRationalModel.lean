import ZeroJCubicRootDescent
import NumberFieldVariableChange

/-! Over the field of a two-division root, a short Mordell curve acquires
a pointed model whose coefficients already belong to the rationals. -/
namespace DyadicDescent
open WeierstrassCurve

theorem mordell_pointed_rational_model (L : Type) [Field L] [NumberField L] (b : ℚ) (nb : b ≠ 0) :
    let E : Affine ℚ := ⟨0,0,0,0,b⟩
    ∀ [ _inst : (E.baseChange L).IsElliptic] [DecidableEq L],
      ∀ P : (E.baseChange L).Point, P ≠ 0 → 2 • P = 0 →
      ∃ C : VariableChange L, C • E.baseChange L = (descentModel (-3*b) (3*b^2)).baseChange L := by
  intro E inst dec P np two
  obtain ⟨x,hx⟩ := mordell_root_of_two_torsion L b P np two
  have nx : x ≠ 0 := by
    rintro rfl
    exact (map_ne_zero (algebraMap ℚ L)).mpr (neg_ne_zero.mpr nb) (by simpa using hx.symm)
  refine ⟨⟨(Units.mk0 x nx)⁻¹,x,0,0⟩,?_⟩
  have hb : (b:L) = -x^3 := by simpa using congrArg Neg.neg hx.symm
  rw [variableChange_def]
  ext <;> simp [E,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    Units.val_inv_eq_inv_val,map_ofNat,hb] <;> ring

theorem mordell_tower_on_rational_model (L : Type) [Field L] [NumberField L] (b : ℚ) (nb : b ≠ 0) :
    let E : Affine ℚ := ⟨0,0,0,0,b⟩
    ∀ [_inst : (E.baseChange L).IsElliptic] [DecidableEq L],
      ∀ P : (E.baseChange L).Point, P ≠ 0 → 2 • P = 0 →
      ∀ S : ℕ → (E.baseChange L).tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ i, 2 • S (i+1) = S i) →
      ∃ T : ℕ → ((descentModel (-3*b) (3*b^2)).baseChange L).tateShafarevich,
        T 0 ≠ 0 ∧ 2 • T 0 = 0 ∧ ∀ i, 2 • T (i+1) = T i := by
  intro E inst dec P np two S nz bottom half
  obtain ⟨C,model⟩ := mordell_pointed_rational_model L b nb P np two
  rw [←model]
  obtain ⟨f,inj⟩ := BSDRootTransport.sha_embedding_of_variable_change (E.baseChange L) C
  refine ⟨fun i => f (S i),fun h => nz (inj (h.trans f.map_zero.symm)),?_,?_⟩
  · rw [←map_nsmul,bottom,map_zero]
  · intro i; rw [←map_nsmul,half]

end DyadicDescent
#print axioms DyadicDescent.mordell_tower_on_rational_model

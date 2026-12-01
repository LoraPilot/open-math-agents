import DivisionModelTower
import SplitKernelConicLift

/-! Simultaneous square coefficients for the two-isogeny descent of a Sha tower. -/

namespace DyadicDescent
open WeierstrassCurve IntermediateField

/-- A single number field supports both square-coefficient isogeny descents. -/
theorem square_division_field_model (E : Affine ℚ) [E.IsElliptic] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (C : VariableChange K) (a b : K),
      C • E.baseChange K = descentModel a b ∧ b ≠ 0 ∧ a^2-4*b ≠ 0 ∧
      IsSquare b ∧ IsSquare (a^2-4*b) := by
  obtain ⟨L,degree,C,a,b,model,hb,hd⟩ := odd_division_field_model E
  let : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let j := algebraMap L (AlgebraicClosure L)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (j b) two_pos
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (j (a^2-4*b)) two_pos
  let K := IntermediateField.adjoin L ({u,v} : Set (AlgebraicClosure L))
  let : FiniteDimensional L K := finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral u) (Algebra.IsIntegral.isIntegral v)
  let : FiniteDimensional ℚ K := Module.Finite.trans L K
  let : NumberField K := ⟨⟩
  let f := algebraMap L K
  have disc : f (a^2-4*b) = (f a)^2-4*f b := by rw [map_sub,map_pow,map_mul,map_ofNat]
  refine ⟨K,inferInstance,inferInstance,C.map f,f a,f b,?_,(map_ne_zero f).mpr hb,
    disc ▸ (map_ne_zero f).mpr hd,?_,?_⟩
  · have eq : E.baseChange K = (E.baseChange L).map f := by
      change E.map _ = (E.map _).map _
      exact (congrArg E.map (IsScalarTower.algebraMap_eq ℚ L K)).trans
        (WeierstrassCurve.map_map E (algebraMap ℚ L) f).symm
    rw [eq,WeierstrassCurve.map_variableChange,model]
    ext <;> simp [descentModel,WeierstrassCurve.map]
  · refine ⟨⟨u,subset_adjoin L _ (by simp)⟩,Subtype.ext ?_⟩
    exact hu.symm.trans (pow_two u)
  · rw [←disc]
    refine ⟨⟨v,subset_adjoin L _ (by simp)⟩,Subtype.ext ?_⟩
    exact hv.symm.trans (pow_two v)

/-- The common square-coefficient model still carries a nonzero doubling tower. -/
theorem square_division_field_tower (E : Affine ℚ) [E.IsElliptic] (s : ℕ → E.tateShafarevich)
    (nz : s 0 ≠ 0) (bot : (2 : ℕ) • s 0 = 0) (step : ∀ i, (2 : ℕ) • s (i+1) = s i) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (C : VariableChange K) (a b : K),
      C • E.baseChange K = descentModel a b ∧ b ≠ 0 ∧ a^2-4*b ≠ 0 ∧
      IsSquare b ∧ IsSquare (a^2-4*b) ∧ ∃ t : ℕ → (descentModel a b).tateShafarevich,
        t 0 ≠ 0 ∧ (2 : ℕ) • t 0 = 0 ∧ ∀ i, (2 : ℕ) • t (i+1) = t i := by
  obtain ⟨K,_,_,C,a,b,model,hb,hd,sq,dsq⟩ := square_division_field_model E
  refine ⟨K,inferInstance,inferInstance,C,a,b,model,hb,hd,sq,dsq,?_⟩
  rw [←model]
  have : (E.baseChange K).IsElliptic := by
    change (E.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  obtain ⟨f,inj⟩ := BSDRootTransport.sha_embedding_of_variable_change (E.baseChange K) C
  obtain ⟨j,hj,h0,hs⟩ := tower_survives_numberField E K s nz bot step
  let r := numberFieldShaRestriction E K
  refine ⟨fun i => f (r (s (j+i))),?_,?_,?_⟩
  · simp only [Nat.add_zero]
    exact fun h => hj (inj (h.trans (map_zero f).symm))
  · exact (map_nsmul f _ _).symm.trans ((congrArg f h0).trans (map_zero f))
  · intro i
    exact (map_nsmul f _ _).symm.trans (congrArg f (hs i))

end DyadicDescent
#print axioms DyadicDescent.square_division_field_model
#print axioms DyadicDescent.square_division_field_tower

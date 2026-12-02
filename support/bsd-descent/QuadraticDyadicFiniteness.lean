import QuadraticFieldTowerDescent
import NumberFieldDyadicFiniteness

/-! Two-primary Sha finiteness over a quadratic extension. -/

namespace DyadicDescent
open WeierstrassCurve BSDRootTransport

private abbrev dyadic (A : Type*) [AddCommGroup A] : Set A :=
  {x | ∃ n : ℕ, (2^n : ℕ) • x = 0}

/-- Finiteness upstairs is equivalent to finiteness for both quadratic characters downstairs. -/
theorem quadratic_dyadic_finiteness {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [L.fixingSubgroup.Normal] [FiniteDimensional F L] (degree : Module.finrank F L = 2) :
    ∃ (d : F) (v : Lˣ), (v : L)^2 = algebraMap F L d ∧ d ≠ 0 ∧
      ((dyadic (E.baseChange L).tateShafarevich).Finite ↔
        (dyadic E.tateShafarevich).Finite ∧
        (dyadic (completedSquareTwist E d).tateShafarevich).Finite) := by
  obtain ⟨d,v,_,root,_,nd,descend⟩ := quadratic_tower_descends_with_signed_root E h₁ h₃ L degree
  let W := completedSquareTwist E d
  let C : VariableChange L := ⟨v,0,0,0⟩
  have eq : C • W.baseChange L = E.baseChange L := twist_root_change E h₁ h₃ d v root
  letI : (E.baseChange L).IsElliptic := by
    change (E.map (algebraMap F L)).IsElliptic
    infer_instance
  have inv : C⁻¹ • E.baseChange L = W.baseChange L := by rw [← eq, inv_smul_smul]
  letI : (W.baseChange L).IsElliptic := inv ▸ (inferInstance : (C⁻¹ • E.baseChange L).IsElliptic)
  letI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr fun h => by
    have hu := (W.baseChange L).isUnit_Δ
    change IsUnit (W.map (algebraMap F L)).Δ at hu
    rw [WeierstrassCurve.map_Δ,h,map_zero] at hu
    exact hu.ne_zero rfl⟩
  refine ⟨d,v,root,nd,?_⟩
  constructor
  · intro fin
    refine ⟨dyadic_finiteness_of_baseChange E fin,dyadic_finiteness_of_baseChange (K := L) W ?_⟩
    obtain ⟨f,inj⟩ : ∃ f : (W.baseChange L).tateShafarevich →+ (E.baseChange L).tateShafarevich,
        Function.Injective f := eq ▸ sha_embedding_of_variable_change (W.baseChange L) C
    apply (fin.preimage inj.injOn).subset
    rintro x ⟨n,h⟩
    exact ⟨n,by rw [← map_nsmul,h,map_zero]⟩
  · rintro ⟨fe,fw⟩
    apply (numberField_no_tower_iff_finite _).mp
    rintro ⟨s,nz,two,step⟩
    rcases descend s nz two (fun n => (step n).symm) with ⟨r,nr,tr,hr⟩ | ⟨r,nr,tr,hr⟩
    · exact (numberField_no_tower_iff_finite E).mpr fe ⟨r,nr,tr,fun n => (hr n).symm⟩
    · exact (numberField_no_tower_iff_finite W).mpr fw ⟨r,nr,tr,fun n => (hr n).symm⟩

end DyadicDescent
#print axioms DyadicDescent.quadratic_dyadic_finiteness

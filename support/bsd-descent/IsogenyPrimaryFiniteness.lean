import TwoIsogenyLayerBound
import NumberFieldDyadicFiniteness
import DivisionModelTower
import Mathlib.GroupTheory.Torsion

/-! Finiteness and order divisibility for both entire two-primary Sha
groups in the explicit two-isogeny descent over a number field. -/
namespace DyadicDescent
open AddCommGroup

private theorem primary_fiber_order {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) [Finite f.ker] [Finite (primaryComponent B 2)] :
    Finite (primaryComponent A 2) ∧ Nat.card (primaryComponent A 2) ∣
      Nat.card f.ker * Nat.card (primaryComponent B 2) := by
  let F : primaryComponent A 2 →+ primaryComponent B 2 :=
    (f.comp (primaryComponent A 2).subtype).codRestrict _ (fun x => by
      obtain ⟨n,hn⟩ := x.property
      exact ⟨n,by change (2^n : ℕ) • f x.val = 0; rw [←map_nsmul,hn,map_zero]⟩)
  let i : F.ker →+ f.ker :=
    (((primaryComponent A 2).subtype).comp F.ker.subtype).codRestrict _ (fun x =>
      congrArg Subtype.val (show F x.val = 0 from x.property))
  have inj : Function.Injective i := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun q : f.ker => q.val) h))
  have : Finite F.ker := Finite.of_injective i inj
  refine ⟨F.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩,?_⟩
  rw [←F.ker.card_mul_index,AddSubgroup.index_ker]
  exact Nat.mul_dvd_mul (AddSubgroup.card_dvd_of_injective i inj) F.range.card_addSubgroup_dvd_card

theorem descent_primary_orders {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let A := primaryComponent (descentModel a b).tateShafarevich 2
    let B := primaryComponent (descentModel (-2*a) (a^2-4*b)).tateShafarevich 2
    (Finite A ↔ Finite B) ∧ (Finite A →
      Nat.card A ∣ Nat.card (descentShaHom a b hb hd).ker * Nat.card B) ∧
      (Finite B → Nat.card B ∣ Nat.card (descentDualShaHom a b hb hd).ker * Nat.card A) := by
  intro A B
  let f := descentShaHom a b hb hd
  let g := descentDualShaHom a b hb hd
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  have : Finite f.ker := finite_forward_sha_kernel a b hb hd
  have : Finite g.ker := by
    change Finite (descentDualShaHom a b hb hd).ker
    rw [dual_sha_kernel_eq_second a b hb hd hd']
    exact finite_forward_sha_kernel (-2*a) (a^2-4*b) hd hd'
  have fw (h : Finite B) := @primary_fiber_order _ _ _ _ f inferInstance h
  have bw (h : Finite A) := @primary_fiber_order _ _ _ _ g inferInstance h
  exact ⟨⟨fun h => (bw h).1,fun h => (fw h).1⟩,fun h => (fw (bw h).1).2,fun h => (bw (fw h).1).2⟩


/-- For each rational elliptic curve, finiteness on its selected dual
descent model over the root field already suffices over the rationals. -/
theorem finite_of_root_field_dual (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      ∃ (C : WeierstrassCurve.VariableChange L) (a b : L), C • E.baseChange L = descentModel a b ∧
        b ≠ 0 ∧ a^2-4*b ≠ 0 ∧
        (Finite (primaryComponent (descentModel (-2*a) (a^2-4*b)).tateShafarevich 2) →
          Finite (primaryComponent E.tateShafarevich 2)) := by
  obtain ⟨L,degree,C,a,b,model,hb,hd⟩ := odd_division_field_model E
  have : FiniteDimensional ℚ L := Module.finite_of_finrank_pos (by omega)
  let : NumberField L := ⟨⟩
  refine ⟨L,inferInstance,degree,C,a,b,model,hb,hd,?_⟩
  intro finiteDual
  have finiteModel := (descent_primary_orders a b hb hd).1.mpr finiteDual
  let : (E.baseChange L).IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  obtain ⟨f,inj⟩ := BSDRootTransport.sha_embedding_of_variable_change (E.baseChange L) C
  rw [←model] at finiteModel
  let lift (x : primaryComponent (E.baseChange L).tateShafarevich 2) :
      primaryComponent (C • E.baseChange L).tateShafarevich 2 :=
    ⟨f x.val,by obtain ⟨n,hn⟩ := x.property; exact ⟨n,by rw [←map_nsmul,hn,map_zero]⟩⟩
  have fin := Finite.of_injective lift (fun _ _ h => Subtype.ext (inj (congrArg (fun q : primaryComponent (C • E.baseChange L).tateShafarevich 2 => q.val) h)))
  exact Set.finite_coe_iff.mpr (dyadic_finiteness_of_baseChange (K := L) E (Set.finite_coe_iff.mp fin))

end DyadicDescent
#print axioms DyadicDescent.descent_primary_orders
#print axioms DyadicDescent.finite_of_root_field_dual

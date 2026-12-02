import SexticTowerObstruction
import NumberFieldDyadicFiniteness

/-! Testing the sextic growth alternative by two consecutive finite Sha layers. -/
namespace DyadicDescent
open WeierstrassCurve

private abbrev layer (A : Type*) [AddCommGroup A] (n : ℕ) :=
  (nsmulAddMonoidHom (α := A) (2^n)).ker

private theorem fourfold_growth {A : Type*} [AddCommGroup A] (n : ℕ)
    (e : Fin 2 × Fin 2 ↪ {x : A // 2 • x = 0 ∧
      ∃ t : ℕ → A, t 0 = x ∧ ∀ j, 2 • t (j+1) = t j})
    [Finite (layer A (n+1))] : 4 * Nat.card (layer A n) ≤ Nat.card (layer A (n+1)) := by
  let f := (nsmulAddMonoidHom (α := A) (2^n)).comp (layer A (n+1)).subtype
  have lift (u) : (e u).val ∈ f.range := by
    obtain ⟨t,start,half⟩ := (e u).property.2
    have mul (j : ℕ) : (2^j : ℕ) • t j = (e u).val := by
      induction j with
      | zero => simpa using start
      | succ j ih => rw [pow_succ,mul_smul,half,ih]
    refine ⟨⟨t n,?_⟩,mul n⟩
    change (2^(n+1) : ℕ) • t n = 0
    rw [pow_succ',mul_smul,mul,(e u).property.1]
  let g (u) : f.range := ⟨(e u).val,lift u⟩
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have lower : 4 ≤ Nat.card f.range := by
    simpa [Nat.card_prod] using Nat.card_le_card_of_injective g
      (fun a b h => e.injective (Subtype.ext (congrArg (fun z : f.range => z.val) h)))
  let k : f.ker ≃ layer A n :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        change (2^(n+1) : ℕ) • x.val = 0
        rw [pow_succ',mul_smul,show (2^n : ℕ) • x.val = 0 from x.property,smul_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have card := f.ker.card_mul_index
  rw [AddSubgroup.index_ker,Nat.card_congr k,mul_comm] at card
  exact card ▸ Nat.mul_le_mul_right _ lower

theorem sextic_slow_layer_descends {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (Q : IntermediateField F (AlgebraicClosure F))
    [NumberField Q] [Q.fixingSubgroup.Normal] [FiniteDimensional F Q]
    (quadratic : Module.finrank F Q = 2)
    (K : IntermediateField Q (AlgebraicClosure Q)) [NumberField K]
    [K.fixingSubgroup.Normal] [FiniteDimensional Q K] (cubic : Module.finrank Q K = 3) :
    let D := (E.baseChange Q).baseChange K
    let tower := fun (A : Type) [AddCommGroup A] => ∃ s : ℕ → A,
      s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, s n = 2 • s (n+1)
    ∃ (C : VariableChange F) (d : F), d ≠ 0 ∧ (C • E).IsCharNeTwoNF ∧
      (∀ n, Nat.card (layer D.tateShafarevich (n+1)) < 4 * Nat.card (layer D.tateShafarevich n) →
        tower D.tateShafarevich → tower E.tateShafarevich ∨
          tower (completedSquareTwist (C • E) d).tateShafarevich) := by
  intro D tower
  obtain ⟨C,d,nd,nf,h⟩ := sextic_tower_curve_twist_or_growth E Q quadratic K cubic
  refine ⟨C,d,nd,nf,fun n slow t => ?_⟩
  rcases h t with base | twist | growth
  · exact Or.inl base
  · exact Or.inr twist
  · obtain ⟨e⟩ := growth 0
    let : (E.baseChange Q).IsElliptic := by
      change (E.map _).IsElliptic
      infer_instance
    let : D.IsElliptic := by
      change ((E.baseChange Q).map _).IsElliptic
      infer_instance
    have two := Set.finite_coe_iff.mp
      (BSDResearch.ShaBridge.finite_registry_torsion_of_explicit D 2 (BSDResearch.finite_shaMultiple_two D))
    let : Finite (layer D.tateShafarevich (n+1)) := Set.finite_coe_iff.mpr
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite two (n+1))
    exact (slow.not_ge (fourfold_growth n e)).elim

end DyadicDescent
#print axioms DyadicDescent.sextic_slow_layer_descends

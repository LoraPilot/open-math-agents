import CubicTowerAlternative
import NumberFieldDyadicFiniteness

/-! A single finite descent computation can exclude new divisible Sha over
a cyclic cubic field once rational two-primary finiteness is known. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cyclic_cubic_finite_certificate (E : Affine ℚ) [E.IsElliptic]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (rational : {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite)
    (n k : ℕ) {S : Type*} [AddCommGroup S] [Finite S]
    (f : S →+ (E.baseChange L).tateShafarevich)
    (cover : ∀ x : (E.baseChange L).tateShafarevich, (2^(n+1) : ℕ) • x = 0 →
      (∃ y, (2^k : ℕ) • y = x) → x ∈ f.range)
    (count : Nat.card S < Nat.card f.ker * (2^(n+1))^2) :
    {x : (E.baseChange L).tateShafarevich | ∃ j : ℕ, (2^j : ℕ) • x = 0}.Finite := by
  let : (E.baseChange L).IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  apply (numberField_no_tower_iff_finite _).mp
  rintro ⟨s,nz,two,step⟩
  obtain base | growth := @cubic_tower_rational_or_rank_two E L _ normal _ degree s nz two
    (fun j => (step j).symm)
  · obtain ⟨t,nt,twoT,halfT⟩ := base
    exact (numberField_no_tower_iff_finite E).mpr rational ⟨t,nt,twoT,fun j => (halfT j).symm⟩
  obtain ⟨e⟩ := growth n
  let d := 2^(n+1)
  let lift (u : Fin d × Fin d) : f.range := ⟨(e u).val,cover _ (e u).property.1 ((e u).property.2 k)⟩
  have inj : Function.Injective lift := fun _ _ h => e.injective (Subtype.ext (congrArg (fun q : f.range => q.val) h))
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have lower : d^2 ≤ Nat.card f.range := by
    simpa [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective lift inj
  have size := f.ker.card_mul_index
  rw [AddSubgroup.index_ker] at size
  exact count.not_ge (size ▸ Nat.mul_le_mul_left (Nat.card f.ker) lower)


theorem cyclic_cubic_finite_iff_small_layer (E : Affine ℚ) [E.IsElliptic]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (rational : {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite) :
    let A := (E.baseChange L).tateShafarevich
    {x : A | ∃ j : ℕ, (2^j : ℕ) • x = 0}.Finite ↔
      ∃ n : ℕ, Nat.card {x : A // (2^(n+1) : ℕ) • x = 0} < (2^(n+1))^2 := by
  intro A
  constructor
  · intro fin
    let D := {x : A // ∃ j : ℕ, (2^j : ℕ) • x = 0}
    have : Finite D := Set.finite_coe_iff.mpr fin
    let n := Nat.card D
    let lift (x : {x : A // (2^(n+1) : ℕ) • x = 0}) : D := ⟨x.val,n+1,x.property⟩
    have le := Nat.card_le_card_of_injective lift (fun _ _ h => Subtype.ext (congrArg (fun q : D => q.val) h))
    refine ⟨n,lt_of_le_of_lt le ?_⟩
    change n < (2^(n+1))^2
    have h := n.lt_two_pow_self
    rw [←pow_mul]
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · rintro ⟨n,h⟩
    let H := (nsmulAddMonoidHom (α := A) (2^(n+1))).ker
    let : (E.baseChange L).IsElliptic := by
      change (E.map (algebraMap ℚ L)).IsElliptic
      infer_instance
    have two := Set.finite_coe_iff.mp
      (BSDResearch.ShaBridge.finite_registry_torsion_of_explicit (E.baseChange L) 2
        (BSDResearch.finite_shaMultiple_two _))
    have : Finite H := Set.finite_coe_iff.mpr
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite two (n+1))
    apply cyclic_cubic_finite_certificate E L degree rational n 0 H.subtype
    · exact fun x hx _ => ⟨⟨x,hx⟩,rfl⟩
    · rw [AddSubgroup.ker_subtype,AddSubgroup.card_bot,one_mul]
      let e : H ≃ {x : A // (2^(n+1) : ℕ) • x = 0} :=
        ⟨fun x => ⟨x.val,x.property⟩,fun x => ⟨x.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩
      exact (Nat.card_congr e).trans_lt h

end DyadicDescent
#print axioms DyadicDescent.cyclic_cubic_finite_certificate
#print axioms DyadicDescent.cyclic_cubic_finite_iff_small_layer

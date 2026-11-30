import SelmerTwoQuotient

/-! Count the first-level Selmer classes lifting to a given dyadic level in
terms of successive registered Sha layers and the rational Kummer kernel. -/

namespace DyadicDescent
open WeierstrassCurve

noncomputable def layerToFirst (E : Affine ℚ) (n : ℕ) := (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).comp (DyadicLayer E (n+1)).subtype

private theorem layer_growth (E : Affine ℚ) (n : ℕ) :
    Nat.card (DyadicLayer E n) * Nat.card (layerToFirst E n).range =
      Nat.card (DyadicLayer E (n+1)) := by
  let f := layerToFirst E n
  let e : f.ker ≃ DyadicLayer E n :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        change (2^(n+1) : ℕ) • x.val = 0
        rw [pow_succ',mul_smul,show (2^n : ℕ) • x.val = 0 from x.property,smul_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cf := f.ker.card_mul_index
  rwa [AddSubgroup.index_ker,Nat.card_congr e] at cf

theorem selmer_survivor_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card (selmerToFirst E n).range * Nat.card (DyadicLayer E n) =
      Nat.card (selmerTwoToSha E).ker * Nat.card (DyadicLayer E (n+1)) := by
  let f := layerToFirst E n
  let g := (selmerTwoToSha E).comp (selmerToFirst E n).range.subtype
  have same : f.range = g.range := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      have killed : 2 • f a = 0 := by
        change 2 • ((2^n : ℕ) • a.val) = 0
        rw [← mul_smul,← pow_succ']; exact a.property
      obtain ⟨u,hu⟩ := (selmer_dyadic_image E 1 (f a)).mpr (by simpa using killed)
      have mem := (selmer_finite_lift_iff E u n).mpr ⟨a.val,hu.symm⟩
      exact ⟨⟨u,mem⟩,hu⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨a,ha⟩ := (selmer_finite_lift_iff E u.val n).mp u.property
      have two := (selmer_dyadic_image E 1 (g u)).mp ⟨u.val,rfl⟩
      have killed : (2^(n+1) : ℕ) • a = 0 := by
        rw [pow_succ',mul_smul,ha]; simpa [g] using two
      exact ⟨⟨a,killed⟩,ha⟩
  let k : g.ker ≃ (selmerTwoToSha E).ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,(selmer_finite_lift_iff E x.val n).mpr
          ⟨0,(smul_zero _).trans (show selmerTwoToSha E x.val = 0 from x.property).symm⟩⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cf := layer_growth E n
  have cg := g.ker.card_mul_index
  change Nat.card (DyadicLayer E n) * Nat.card f.range = _ at cf
  rw [same] at cf
  rw [AddSubgroup.index_ker,Nat.card_congr k] at cg
  rw [← cf,← cg]; ac_rfl

theorem eventual_sha_growth_factor (E : Affine ℚ) [E.IsElliptic] :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card (DyadicLayer E (n+1)) =
      Nat.card (DyadicLayer E n) * Nat.card (layerToFirst E N).range := by
  classical
  have finiteLayer (n : ℕ) : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
      (Set.finite_coe_iff.mp (OMA.solution E)) n)
  have dec : Antitone (fun n => (layerToFirst E n).range) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨a,rfl⟩ := hx
    have h : 2 • a.val ∈ DyadicLayer E (n+1) := by
      change (2^(n+1) : ℕ) • (2 • a.val) = 0
      rw [← mul_smul,← pow_succ]; exact a.property
    exact ⟨⟨2 • a.val,h⟩, (mul_smul (2^n : ℕ) 2 a.val).symm⟩
  let c (n : ℕ) := Nat.card (layerToFirst E n).range
  have ex : ∃ k, ∃ n, c n = k := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec ex
  refine ⟨N,fun n hn => ?_⟩
  have : Finite (layerToFirst E N).range := Finite.of_surjective _ (layerToFirst E N).rangeRestrict_surjective
  have le : c n ≤ c N := Nat.card_le_card_of_injective
    (AddSubgroup.inclusion (dec hn)) (AddSubgroup.inclusion_injective _)
  have ge : c N ≤ c n := hN ▸ Nat.find_min' ex ⟨n,rfl⟩
  exact (layer_growth E n).symm.trans (congrArg (Nat.card (DyadicLayer E n) * ·) (le_antisymm le ge))

end DyadicDescent
#print axioms DyadicDescent.selmer_survivor_count
#print axioms DyadicDescent.eventual_sha_growth_factor

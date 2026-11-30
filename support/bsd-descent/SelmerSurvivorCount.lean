import SelmerTwoQuotient

/-! Count the first-level Selmer classes lifting to a given dyadic level in
terms of successive registered Sha layers and the rational Kummer kernel. -/

namespace DyadicDescent
open WeierstrassCurve

theorem selmer_survivor_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card (selmerToFirst E n).range * Nat.card (DyadicLayer E n) =
      Nat.card (selmerTwoToSha E).ker * Nat.card (DyadicLayer E (n+1)) := by
  let f := (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).comp (DyadicLayer E (n+1)).subtype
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
  let e : f.ker ≃ DyadicLayer E n :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        change (2^(n+1) : ℕ) • x.val = 0
        rw [pow_succ',mul_smul,show (2^n : ℕ) • x.val = 0 from x.property,smul_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let k : g.ker ≃ (selmerTwoToSha E).ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,(selmer_finite_lift_iff E x.val n).mpr
          ⟨0,(smul_zero _).trans (show selmerTwoToSha E x.val = 0 from x.property).symm⟩⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cf := f.ker.card_mul_index
  have cg := g.ker.card_mul_index
  rw [AddSubgroup.index_ker,Nat.card_congr e,same] at cf
  rw [AddSubgroup.index_ker,Nat.card_congr k] at cg
  rw [← cf,← cg]; ac_rfl

end DyadicDescent
#print axioms DyadicDescent.selmer_survivor_count

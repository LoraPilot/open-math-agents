import SelmerProjection

/-! An exact count of raw locally soluble cocycles in each dyadic layer.
The contribution of principal cocycles is determined at level two. -/

namespace DyadicDescent
open WeierstrassCurve

private def torsionLayer (A : Type*) [AddCommGroup A] (m : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) m).ker

private theorem fiber_count {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (surj : Function.Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  rw [← f.ker.card_mul_index,AddSubgroup.index_ker]
  exact congrArg (Nat.card f.ker * ·) (Nat.card_congr
    (Equiv.ofBijective (fun y : f.range => y.val) ⟨Subtype.val_injective,fun b =>
      ⟨⟨b,surj b⟩,rfl⟩⟩))

private theorem layer_count {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (m : ℕ)
    (surj : ∀ b : B, m • b = 0 → ∃ a : A, m • a = 0 ∧ f a = b) :
    Nat.card (torsionLayer A m) = Nat.card (torsionLayer f.ker m) * Nat.card (torsionLayer B m) := by
  let F : torsionLayer A m →+ torsionLayer B m :=
    (f.comp (torsionLayer A m).subtype).codRestrict _ (fun a => by
      change m • f a.val=0
      rw [← map_nsmul,show m • a.val = 0 from a.property,map_zero])
  have onto : Function.Surjective F := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha,eq⟩ := surj b hb
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  let e : F.ker ≃ torsionLayer f.ker m :=
    { toFun := fun a => ⟨⟨a.val.val,congrArg Subtype.val (show F a.val=0 from a.property)⟩,Subtype.ext a.val.property⟩
      invFun := fun b => ⟨⟨b.val.val,congrArg Subtype.val (show m • b.val = 0 from b.property)⟩,Subtype.ext b.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [fiber_count F onto,Nat.card_congr e]

private theorem divisible_count {A : Type*} [AddCommGroup A]
    (div : ∀ a : A, ∃ b : A, (2 : ℕ) • b = a) (n : ℕ) :
    Nat.card (torsionLayer A (2^n)) = Nat.card (torsionLayer A 2)^n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b => Subtype.ext ((one_nsmul a.val).symm.trans
      ((show (1 : ℕ) • a.val = 0 from a.property).trans
      ((show (1 : ℕ) • b.val = 0 from b.property).symm.trans (one_nsmul b.val))))⟩,⟨0⟩⟩
  | succ n ih =>
    let F : torsionLayer A (2^(n+1)) →+ torsionLayer A (2^n) :=
      ((nsmulAddMonoidHom (α := A) 2).comp (torsionLayer A (2^(n+1))).subtype).codRestrict _
        (fun a => by change (2^n : ℕ) • (2 • a.val)=0; rw [← mul_smul,← pow_succ]; exact a.property)
    have onto : Function.Surjective F := by
      rintro ⟨a,ha⟩
      obtain ⟨b,hb⟩ := div a
      exact ⟨⟨b,by change (2^(n+1) : ℕ) • b=0; rw [pow_succ,mul_smul,hb]; exact ha⟩,Subtype.ext hb⟩
    let e : F.ker ≃ torsionLayer A 2 :=
      { toFun := fun a => ⟨a.val.val,congrArg Subtype.val (show F a.val=0 from a.property)⟩
        invFun := fun b => ⟨⟨b.val,by change (2^(n+1) : ℕ) • b.val=0; rw [pow_succ,mul_smul,
          show (2 : ℕ) • b.val=0 from b.property,smul_zero]⟩,Subtype.ext b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [fiber_count F onto,Nat.card_congr e,ih,pow_succ']

/-- The principal part grows by the same factor at every level. Thus testing
stabilization by cocycle counts only requires the principal factor at level two. -/
theorem selmer_cocycle_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card {c : selmerCocycles E // (2^n : ℕ) • c=0} =
      Nat.card {b : (cocycleProjection E).ker // (2 : ℕ) • b=0}^n *
      Nat.card {s : E.tateShafarevich // (2^n : ℕ) • s=0} := by
  exact (layer_count (cocycleProjection E) _ (projection_dyadic_surjective E n)).trans
    (congrArg (· * Nat.card (torsionLayer E.tateShafarevich (2^n)))
      (divisible_count (principal_kernel_two_divisible E) n))

end DyadicDescent
#print axioms DyadicDescent.selmer_cocycle_count

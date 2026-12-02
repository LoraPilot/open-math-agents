import RationalDyadicCosets

/-! Exact finite-level Kummer count over a number field. -/
namespace DyadicDescent
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K]

def galoisFixedPoints (E : Affine K) : AddSubgroup E.galoisRepresentation where
  carrier := {P | ∀ g, E.galoisRepresentation.ρ g P = P}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun x y g => (map_add _ _ _).trans (congrArg₂ (· + ·) (x g) (y g))
  neg_mem' := fun x g => (map_neg _ _).trans (congrArg Neg.neg (x g))

theorem dyadic_kummer_quotient {E : Affine K} [E.IsElliptic] (n : ℕ) :
    let m := 2^n
    let A := galoisFixedPoints E
    Nonempty ((selmerAtToSha E m).ker ≃ (A ⧸ (nsmulAddMonoidHom (α := A) m).range)) := by
  intro m A
  classical
  let f := selmerAtToSha E m
  choose P a fixed val rep using fun x : f.ker => (selmer_kernel_at_iff E m x.val).mp x.property
  let u (x : f.ker) : A := ⟨m • P x,fixed x⟩
  let H := (nsmulAddMonoidHom (α := A) m).range
  let lift (x : f.ker) : A ⧸ H := QuotientAddGroup.mk (u x)
  refine ⟨Equiv.ofBijective lift ⟨?_,?_⟩⟩
  · intro x y h
    obtain ⟨R,hR⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Subtype.ext
    rw [← rep x,← rep y]
    apply (kummer_classes_equal_at_iff E m _ _ _ _ (val x) (val y)).mpr
    exact ⟨R.val,R.property,by
      rw [nsmul_sub]
      have hr := congrArg (fun z : A => z.val) hR
      simpa only [nsmulAddMonoidHom_apply,AddSubgroup.coe_nsmul,AddSubgroup.coe_sub,u] using hr⟩
  · intro z
    induction z using QuotientAddGroup.induction_on with
    | _ T =>
      obtain ⟨Q,hQ⟩ := dyadic_preimage E T.val n
      have mul : m • Q = T.val := hQ
      obtain ⟨c,hc,zero⟩ := exists_kummer_representative_at E m Q (by
        intro g; rw [mul]; exact T.property g)
      let x : f.ker := ⟨QuotientAddGroup.mk c,zero⟩
      obtain ⟨R,hr,eq⟩ := (kummer_classes_equal_at_iff E m (a x) c (P x) Q (val x) hc).mp (rep x)
      refine ⟨x,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨⟨R,hr⟩,Subtype.ext ?_⟩⟩
      change m • R = m • P x - T.val
      simpa only [nsmul_sub,mul] using eq

theorem dyadic_selmer_card (E : Affine K) [E.IsElliptic] (n : ℕ) :
    let m := 2^n
    let A := galoisFixedPoints E
    Nat.card (SelmerAt E m) = Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) *
      Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) m).ker) := by
  intro m A
  let f := selmerAtToSha E m
  have image : f.range = (nsmulAddMonoidHom (α := E.tateShafarevich) m).ker := by
    ext x
    exact selmer_dyadic_image E n x
  obtain ⟨e⟩ := dyadic_kummer_quotient (E := E) n
  have count := f.ker.card_mul_index
  rw [AddSubgroup.index_ker,image,Nat.card_congr e] at count
  exact count.symm

end DyadicDescent
#print axioms DyadicDescent.dyadic_kummer_quotient
#print axioms DyadicDescent.dyadic_selmer_card

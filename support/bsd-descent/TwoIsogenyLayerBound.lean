import FiniteIsogenyShaKernel
import Mathlib.GroupTheory.Index

namespace DyadicDescent
open NumberField

/-- The first dyadic layer over the two-division field is bounded by the
product of the numbers of forward and normalized dual kernel classes. -/
theorem two_isogeny_layer_bound {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let A := (descentModel a b).tateShafarevich
    let H := (nsmulAddMonoidHom (α := A) 2).ker
    Finite H ∧ Nat.card H ≤ Nat.card (descentShaHom a b hb hd).ker *
      Nat.card (descentDualShaHom a b hb hd).ker := by
  intro A H
  let f := descentShaHom a b hb hd
  let g := descentDualShaHom a b hb hd
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  letI : Finite f.ker := finite_forward_sha_kernel a b hb hd
  letI : Finite g.ker := by
    change Finite (descentDualShaHom a b hb hd).ker
    rw [dual_sha_kernel_eq_second a b hb hd hd']
    exact finite_forward_sha_kernel (-2*a) (a^2-4*b) hd hd'
  let F : H →+ g.ker := (f.comp H.subtype).codRestrict _ (fun x =>
    (descent_dual_after_forward a b hb hd x.val).trans x.property)
  let i : F.ker → f.ker := fun x =>
    ⟨x.val.val, congrArg Subtype.val (show F x.val = 0 from x.property)⟩
  have inj : Function.Injective i := fun _ _ eq =>
    Subtype.ext (Subtype.ext (congrArg (fun q : f.ker => q.val) eq))
  letI : Finite F.ker := Finite.of_injective i inj
  refine ⟨F.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩,?_⟩
  rw [← F.ker.card_mul_index, AddSubgroup.index_ker]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective i inj)
    (Nat.card_le_card_of_injective _ (Subtype.val_injective : Function.Injective F.range.subtype))

end DyadicDescent
#print axioms DyadicDescent.two_isogeny_layer_bound

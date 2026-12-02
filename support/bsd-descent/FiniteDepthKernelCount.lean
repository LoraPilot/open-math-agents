import FiniteDepthDualImage

/-! At stabilized depth, the surviving source two-torsion is counted by
the product of the surviving forward and dual kernels. -/
namespace DyadicDescent

theorem eventual_isogeny_survivor_count {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : (descentModel a b).tateShafarevich //
        2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x} =
      Nat.card {x : f.ker // ∃ w, (2^n : ℕ) • w = x.val} *
      Nat.card {y : g.ker // ∃ w, (2^n : ℕ) • w = y.val} := by
  classical
  intro f g
  obtain ⟨N,exactness⟩ := eventual_dual_kernel_image a b hb hd
  refine ⟨N,fun n hn => ?_⟩
  let A := {x : (descentModel a b).tateShafarevich // 2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x}
  let B := {x : f.ker // ∃ w, (2^n : ℕ) • w = x.val}
  let C := {y : g.ker // ∃ w, (2^n : ℕ) • w = y.val}
  let push (x : A) : C := ⟨⟨f x.val,(descent_dual_after_forward a b hb hd _).trans x.property.1⟩,
    (exactness n hn _).2 ⟨x.val,x.property.1,rfl,x.property.2⟩⟩
  have onto : Function.Surjective push := by
    intro y
    obtain ⟨x,two,h,deep⟩ := (exactness n hn y.val).1 y.property
    exact ⟨⟨x,two,deep⟩,Subtype.ext (Subtype.ext h)⟩
  let lift := Function.surjInv onto
  have back := Function.rightInverse_surjInv onto
  have image (y : C) : f (lift y).val = y.val.val := congrArg (fun c : C => c.val.val) (back y)
  let diff (x : A) : B := ⟨⟨x.val-(lift (push x)).val,by
    change f (_-_) = 0; rw [map_sub,image]; exact sub_self _⟩,by
    obtain ⟨w,hw⟩ := x.property.2
    obtain ⟨v,hv⟩ := (lift (push x)).property.2
    exact ⟨w-v,by rw [smul_sub,hw,hv]⟩⟩
  let join (p : B × C) : A := ⟨p.1.val.val+(lift p.2).val,by
    have kill := (descent_dual_after_forward a b hb hd p.1.val.val).symm
    change 2 • p.1.val.val = g (f p.1.val.val) at kill
    rw [show f p.1.val.val = 0 from p.1.val.property,map_zero] at kill
    rw [smul_add,kill,(lift p.2).property.1,add_zero],by
    obtain ⟨u,hu⟩ := p.1.property
    obtain ⟨v,hv⟩ := (lift p.2).property.2
    exact ⟨u+v,by rw [smul_add,hu,hv]⟩⟩
  have pj (p : B × C) : push (join p) = p.2 := by
    apply Subtype.ext; apply Subtype.ext
    change f (_+_) = _
    rw [map_add,show f p.1.val.val = 0 from p.1.val.property,zero_add,image]
  let e : A ≃ B × C := {
    toFun := fun x => (diff x,push x)
    invFun := join
    left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
    right_inv := fun p => Prod.ext (Subtype.ext (Subtype.ext (by
      change p.1.val.val+(lift p.2).val-(lift (push (join p))).val = _
      rw [pj,add_sub_cancel_right]))) (pj p) }
  exact (Nat.card_congr e).trans (Nat.card_prod B C)

end DyadicDescent
#print axioms DyadicDescent.eventual_isogeny_survivor_count

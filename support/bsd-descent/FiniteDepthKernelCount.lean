import FiniteDepthDualImage

/-! At stabilized depth, the surviving source two-torsion is counted by
the product of the surviving forward and dual kernels. -/
namespace DyadicDescent

private theorem count_at_cutoff {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (f : P →+ Q) (g : Q →+ P) (gf : ∀ x, g (f x) = 2 • x) (fg : ∀ y, f (g y) = 2 • y)
    (n : ℕ) (cut : ∀ y : g.ker, (∃ z, (2^n : ℕ) • z = y.val) →
      ∀ k : ℕ, ∃ z, (2^k : ℕ) • z = y.val) :
    Nat.card {x : P // 2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x} =
      Nat.card {x : f.ker // ∃ w, (2^n : ℕ) • w = x.val} *
      Nat.card {y : g.ker // ∃ w, (2^n : ℕ) • w = y.val} := by
  classical
  have exactness (y : g.ker) : (∃ z, (2^n : ℕ) • z = y.val) ↔
      ∃ x : P, 2 • x = 0 ∧ f x = y.val ∧ ∃ w, (2^n : ℕ) • w = x := by
    constructor
    · intro hit
      obtain ⟨z,hz⟩ := cut y hit (n+1)
      let v := (2^n : ℕ) • z
      have twice : 2 • v = y.val := by dsimp [v]; rw [←mul_smul,←pow_succ',hz]
      exact ⟨g v,by rw [←map_nsmul,twice]; exact y.property,
        (fg v).trans twice,g z,(map_nsmul g _ _).symm⟩
    · rintro ⟨x,_,fx,w,hw⟩
      exact ⟨f w,(map_nsmul f _ _).symm.trans ((congrArg f hw).trans fx)⟩
  let A := {x : P // 2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x}
  let B := {x : f.ker // ∃ w, (2^n : ℕ) • w = x.val}
  let C := {y : g.ker // ∃ w, (2^n : ℕ) • w = y.val}
  let push (x : A) : C := ⟨⟨f x.val,(gf _).trans x.property.1⟩,
    (exactness _).2 ⟨x.val,x.property.1,rfl,x.property.2⟩⟩
  have onto : Function.Surjective push := by
    intro y
    obtain ⟨x,two,h,deep⟩ := (exactness y.val).1 y.property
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
    have kill := (gf p.1.val.val).symm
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

theorem eventual_isogeny_survivor_count {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : (descentModel a b).tateShafarevich //
        2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x} =
      Nat.card {x : f.ker // ∃ w, (2^n : ℕ) • w = x.val} *
      Nat.card {y : g.ker // ∃ w, (2^n : ℕ) • w = y.val} := by
  intro f g
  obtain ⟨N,cut⟩ := sha_kernel_depth_cutoff a b hb hd
  exact ⟨N,fun n hn => count_at_cutoff f g (descent_dual_after_forward a b hb hd)
    (descent_forward_after_dual a b hb hd) n (fun y => ((cut n hn).2 y).mp)⟩

theorem eventual_isogenous_survivor_equality {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card {x : (descentModel a b).tateShafarevich //
        2 • x = 0 ∧ ∃ w, (2^n : ℕ) • w = x} =
      Nat.card {y : (descentModel (-2*a) (a^2-4*b)).tateShafarevich //
        2 • y = 0 ∧ ∃ w, (2^n : ℕ) • w = y} := by
  obtain ⟨N,cut⟩ := sha_kernel_depth_cutoff a b hb hd
  refine ⟨N,fun n hn => ?_⟩
  let f := descentShaHom a b hb hd
  let g := descentDualShaHom a b hb hd
  have gf := descent_dual_after_forward a b hb hd
  have fg := descent_forward_after_dual a b hb hd
  rw [count_at_cutoff f g gf fg n (fun y => ((cut n hn).2 y).mp),
    count_at_cutoff g f fg gf n (fun x => ((cut n hn).1 x).mp),Nat.mul_comm]

end DyadicDescent
#print axioms DyadicDescent.eventual_isogeny_survivor_count
#print axioms DyadicDescent.eventual_isogenous_survivor_equality

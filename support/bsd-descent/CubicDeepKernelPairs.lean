import CubicKernelProduct

/-! Detect a cubic tower using only the kernel classes divisible by every power
of two in the ambient Sha group. -/
namespace DyadicDescent
open WeierstrassCurve

def halvableKernel {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :=
  {x : f.ker // ∀ k : ℕ, ∃ y : A, (2^k : ℕ) • y = x.val}

private theorem deep_kernel_pairs {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A →+ B) (G : B →+ A) (X : Fin 2 × Fin 2 → A)
    (faithful : Function.Injective X) (deep : ∀ u (k : ℕ), ∃ y, (2^k : ℕ) • y = X u)
    (kill : ∀ u, G (F (X u)) = 0) :
    Nonempty ((Fin 2 × Fin 2) ↪ (halvableKernel F × halvableKernel G)) := by
  classical
  let Y (u : Fin 2 × Fin 2) := F (X u)
  let r := Function.invFun Y
  have same (u) : Y (r (Y u)) = Y u := Function.apply_invFun_apply
  let right (u) : halvableKernel G :=
    ⟨⟨Y u,kill u⟩,
      fun k => by
        obtain ⟨y,hy⟩ := deep u k
        exact ⟨F y,(map_nsmul F _ _).symm.trans (congrArg F hy)⟩⟩
  let left (u) : halvableKernel F :=
    ⟨⟨X u - X (r (Y u)),by change F (_ - _) = 0; rw [map_sub]; exact sub_eq_zero.mpr (same u).symm⟩,
      fun k => by
        obtain ⟨y,hy⟩ := deep u k
        obtain ⟨z,hz⟩ := deep (r (Y u)) k
        exact ⟨y-z,by rw [smul_sub,hy,hz]⟩⟩
  refine ⟨⟨fun u => (left u,right u),fun u v h => ?_⟩⟩
  have eqY : Y u = Y v := congrArg (fun p : halvableKernel F × halvableKernel G => p.2.val.val) h
  have eqX : X u - X (r (Y u)) = X v - X (r (Y v)) :=
    congrArg (fun p : halvableKernel F × halvableKernel G => p.1.val.val) h
  rw [eqY] at eqX
  exact faithful (sub_left_inj.mp eqX)


theorem cubic_tower_deep_kernel_pairs (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    [(E.baseChange L).IsElliptic] [DecidableEq L]
    (P : (E.baseChange L).Point) (np : P ≠ 0) (tp : 2 • P = 0)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0)
    (step : ∀ n, S n = 2 • S (n+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
    ∃ (C : VariableChange L) (a b : L), C • E.baseChange L = descentModel a b ∧
      ∃ (hb : b ≠ 0) (hd : a^2-4*b ≠ 0),
        Nonempty ((Fin 2 × Fin 2) ↪
          (halvableKernel (descentShaHom a b hb hd) × halvableKernel (descentDualShaHom a b hb hd))) := by
  obtain rational | growth := @cubic_tower_rational_or_rank_two E L _ normal _ degree S nz bot step
  · exact Or.inl rational
  obtain ⟨C,a,b,model,hb,hd,_⟩ := pointed_model_tower (E.baseChange L) P np tp S nz bot
    (fun n => (step n).symm)
  refine Or.inr ⟨C,a,b,model,hb,hd,?_⟩
  have transport : ∃ f : (E.baseChange L).tateShafarevich →+ (descentModel a b).tateShafarevich,
      Function.Injective f := by
    rw [←model]
    exact BSDRootTransport.sha_embedding_of_variable_change (E.baseChange L) C
  obtain ⟨f,inj⟩ := transport
  obtain ⟨e⟩ := growth 0
  let F := descentShaHom a b hb hd
  let G := descentDualShaHom a b hb hd
  let X (u : Fin 2 × Fin 2) := f (e u).val
  have deep (u) (k : ℕ) : ∃ y, (2^k : ℕ) • y = X u := by
    obtain ⟨y,hy⟩ := (e u).property.2 k
    exact ⟨f y,(map_nsmul f _ _).symm.trans (congrArg f hy)⟩
  refine deep_kernel_pairs F G X (fun _ _ h => e.injective (Subtype.ext (inj h))) deep ?_
  intro u
  exact (descent_dual_after_forward a b hb hd _).trans
      ((map_nsmul f 2 _).symm.trans ((congrArg f (e u).property.1).trans f.map_zero))

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_deep_kernel_pairs

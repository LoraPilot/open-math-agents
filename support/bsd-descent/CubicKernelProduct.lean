import CubicTowerAlternative
import PointedModelTower
import TwoIsogenyLayerBound

/-! A cubic tower that does not descend forces four classes in the product of the
forward and dual isogeny kernels of a pointed model. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_tower_kernel_product (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    [(E.baseChange L).IsElliptic] [DecidableEq L]
    (P : (E.baseChange L).Point) (np : P ≠ 0) (tp : 2 • P = 0)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0)
    (step : ∀ n, S n = 2 • S (n+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
    ∃ (C : VariableChange L) (a b : L), C • E.baseChange L = descentModel a b ∧
      ∃ (hb : b ≠ 0) (hd : a^2-4*b ≠ 0),
        4 ≤ Nat.card (descentShaHom a b hb hd).ker * Nat.card (descentDualShaHom a b hb hd).ker := by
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
  let H := (nsmulAddMonoidHom (α := (descentModel a b).tateShafarevich) 2).ker
  let lift (u : Fin 2 × Fin 2) : H :=
    ⟨f (e u).val, (map_nsmul f 2 _).symm.trans ((congrArg f (e u).property.1).trans f.map_zero)⟩
  have faithful : Function.Injective lift := fun _ _ h =>
    e.injective (Subtype.ext (inj (congrArg Subtype.val h)))
  obtain ⟨finite,bound⟩ := two_isogeny_layer_bound a b hb hd
  let : Finite H := finite
  have lower : 4 ≤ Nat.card H := by simpa using Nat.card_le_card_of_injective lift faithful
  exact lower.trans bound

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_kernel_product

import QuadraticFieldTowerDescent
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

/-! Quadratic tower descent starting from an arbitrary Weierstrass equation. -/
namespace DyadicDescent
open WeierstrassCurve BSDRootTransport

private theorem tower_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (inj : Function.Injective f) (S : ℕ → A)
    (nz : S 0 ≠ 0) (two : 2 • S 0 = 0) (half : ∀ n, S n = 2 • S (n+1)) :
    ∃ R : ℕ → B, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  refine ⟨fun n => f (S n),fun h => nz (inj (h.trans f.map_zero.symm)),?_,?_⟩
  · rw [← map_nsmul,two,map_zero]
  · intro n
    exact (congrArg f (half n)).trans (map_nsmul f _ _)

theorem quadratic_weierstrass_tower_descent {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (L : IntermediateField F (AlgebraicClosure F))
    [NumberField L] [normal : L.fixingSubgroup.Normal] [FiniteDimensional F L]
    (degree : Module.finrank F L = 2) :
    ∃ (C : VariableChange F) (d : F), (C • E).IsCharNeTwoNF ∧ d ≠ 0 ∧
      ∀ S : ℕ → (E.baseChange L).tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, S n = 2 • S (n+1)) →
        (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
        ∃ R : ℕ → (completedSquareTwist (C • E) d).tateShafarevich,
          R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1) := by
  let : Invertible (2 : F) := invertibleOfNonzero (by norm_num)
  let C := E.toCharNeTwoNF
  let W := C • E
  obtain ⟨d,nd,descend⟩ := quadratic_tower_descends_to_curve_or_twist W
    W.a₁_of_isCharNeTwoNF W.a₃_of_isCharNeTwoNF L degree
  refine ⟨C,d,E.toCharNeTwoNF_spec,nd,fun S nz two half => ?_⟩
  let : (E.baseChange L).IsElliptic := ⟨by
    change IsUnit (E.map _).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _⟩
  have up : ∃ f : (E.baseChange L).tateShafarevich →+ (W.baseChange L).tateShafarevich,
      Function.Injective f := by
    have eq : C.baseChange L • E.baseChange L = W.baseChange L :=
      WeierstrassCurve.map_variableChange E C (algebraMap F L)
    exact eq ▸ sha_embedding_of_variable_change (E.baseChange L) (C.baseChange L)
  obtain ⟨f,inj⟩ := up
  obtain ⟨U,nu,tu,hu⟩ := tower_image f inj S nz two half
  rcases descend U nu tu hu with ⟨R,nr,tr,hr⟩ | twist
  · obtain ⟨g,ig,_⟩ := sha_embedding_of_point_map E W C rfl
    exact Or.inl (tower_image g ig R nr tr hr)
  · exact Or.inr twist

end DyadicDescent
#print axioms DyadicDescent.quadratic_weierstrass_tower_descent

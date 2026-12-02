import QuadraticWeierstrassTower
import CubicTowerAlternative

/-! A quadratic resolvent followed by a cyclic cubic extension gives three
possible witnesses to an infinite doubling tower over the sextic field. -/
namespace DyadicDescent
open WeierstrassCurve

private abbrev Tower (A : Type*) [AddCommGroup A] :=
  ∃ s : ℕ → A, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, s n = 2 • s (n+1)

theorem sextic_tower_curve_twist_or_growth {F : Type} [Field F] [NumberField F]
    (E : Affine F) [E.IsElliptic] (Q : IntermediateField F (AlgebraicClosure F))
    [NumberField Q] [Q.fixingSubgroup.Normal] [FiniteDimensional F Q]
    (quadratic : Module.finrank F Q = 2)
    (K : IntermediateField Q (AlgebraicClosure Q)) [NumberField K]
    [K.fixingSubgroup.Normal] [FiniteDimensional Q K] (cubic : Module.finrank Q K = 3) :
    let D := (E.baseChange Q).baseChange K
    ∃ (C : VariableChange F) (d : F), d ≠ 0 ∧ (C • E).IsCharNeTwoNF ∧
      (Tower D.tateShafarevich → Tower E.tateShafarevich ∨
        Tower (completedSquareTwist (C • E) d).tateShafarevich ∨
        ∀ i : ℕ, let m := 2^(i+1)
          Nonempty ((Fin m × Fin m) ↪ {x : D.tateShafarevich //
            m • x = 0 ∧ ∃ t : ℕ → D.tateShafarevich, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n})) := by
  intro D
  obtain ⟨C,d,nf,nd,descend⟩ := quadratic_weierstrass_tower_descent E Q quadratic
  refine ⟨C,d,nd,nf,?_⟩
  rintro ⟨s,nz,two,half⟩
  rcases cubic_tower_base_or_coherent_rank_two (E.baseChange Q) K cubic s nz two half with
    ⟨r,nr,tr,hr⟩ | growth
  · rcases descend r nr tr hr with base | twist
    · exact Or.inl base
    · exact Or.inr (Or.inl twist)
  · exact Or.inr (Or.inr growth)

end DyadicDescent
#print axioms DyadicDescent.sextic_tower_curve_twist_or_growth

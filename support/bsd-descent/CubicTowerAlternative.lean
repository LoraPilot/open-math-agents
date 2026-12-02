import CubicFixedTowerDescent
import CubicTowerGrowth
import KernelLift

/-! A cyclic cubic tower either descends to ℚ or forces quadratic growth in divisible torsion. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cubic_tower_base_or_coherent_rank_two {F : Type} [Field F] [NumberField F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional F L] (degree : Module.finrank F L = 3) :
    let D := E.baseChange L
    ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∀ i : ℕ, let d := 2^(i+1)
               Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich //
                 d • x = 0 ∧ ∃ t : ℕ → D.tateShafarevich, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n}) := by
  intro D S nz two halves
  let e := intermediateClosureEquiv L
  let A := E.galoisRepresentation
  let : DistribMulAction (Field.absoluteGaloisGroup F) A :=
    { smul := fun g x => A.ρ g x
      one_smul := fun x => by change A.ρ (1 : Field.absoluteGaloisGroup F) x = x; rw [map_one]; rfl
      mul_smul := fun g h x => congrArg (fun m : A →L[ℤ] A => m x) (map_mul A.ρ g h)
      smul_zero := fun g => map_zero (A.ρ g)
      smul_add := fun g => map_add (A.ρ g) }
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul (Field.absoluteGaloisGroup F) A :=
    ⟨continuous_prod_of_discrete_right.mpr (fun x => IsogenyFiber.orbit_continuous E x)⟩
  obtain ⟨σ, nonid, period⟩ := @cubic_generator_of_degree F _ _ L normal _ degree
  obtain ⟨T,periodT,descend⟩ := @cubic_fixed_tower_descent F _ _ E L _ normal _ degree e σ nonid period _ _ (fun _ _ => rfl)
  obtain ⟨U,un,ut,step,fixed | trace⟩ :=
    cubic_trace_tower T periodT S nz two (fun n => (halves n).symm)
  · exact Or.inl (descend U un ut (fun n => (step n).symm) (fixed 0))
  · exact Or.inr fun i => cubic_tower_coherent_embedding T periodT U un ut step (trace 0) i

theorem cubic_tower_rational_or_coherent_rank_two (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3) :
    let D := E.baseChange L
    ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∀ i : ℕ, let d := 2^(i+1)
               Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich //
                 d • x = 0 ∧ ∃ t : ℕ → D.tateShafarevich, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n}) := by
  let h := @cubic_tower_base_or_coherent_rank_two ℚ Rat.instField inferInstance E L
    inferInstance normal inferInstance degree
  let downstairs : Prop := ∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧
    2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)
  let result (D : Affine L) := ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
    (∀ n, S n = 2 • S (n+1)) → downstairs ∨ ∀ i : ℕ, let d := 2^(i+1)
    Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich // d • x = 0 ∧
      ∃ t : ℕ → D.tateShafarevich, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n})
  change result _
  have transport (a b : Algebra ℚ L) :
      result (@WeierstrassCurve.baseChange ℚ _ E L _ a) →
      result (@WeierstrassCurve.baseChange ℚ _ E L _ b) := by
    rw [Subsingleton.elim a b]
    exact id
  exact transport _ _ h


theorem cubic_tower_rational_or_rank_two (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3) :
    let D := E.baseChange L
    ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ n, S n = 2 • S (n+1)) →
      (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ n, R n = 2 • R (n+1)) ∨
      ∀ i : ℕ, let d := 2^(i+1)
               Nonempty ((Fin d × Fin d) ↪ {x : D.tateShafarevich //
                 d • x = 0 ∧ ∀ k : ℕ, ∃ y : D.tateShafarevich, (2^k : ℕ) • y = x}) := by
  intro D S nz two halves
  obtain rational | growth := @cubic_tower_rational_or_coherent_rank_two E L _ normal _ degree S nz two halves
  · exact Or.inl rational
  right
  intro i d
  obtain ⟨e⟩ := growth i
  refine ⟨⟨fun u => ⟨(e u).val,(e u).property.1,?_⟩,?_⟩⟩
  · obtain ⟨t,start,half⟩ := (e u).property.2
    intro k
    refine ⟨t k,?_⟩
    induction k with
    | zero => simpa using start
    | succ k ih => rw [pow_succ,mul_smul,half,ih]
  · intro u v eq
    exact e.injective (Subtype.ext (congrArg (fun z : {x : D.tateShafarevich // d • x = 0 ∧ ∀ k : ℕ, ∃ y : D.tateShafarevich, (2^k : ℕ) • y = x} => z.val) eq))

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_rational_or_rank_two

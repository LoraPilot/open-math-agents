import QuadraticFieldTowerDescent
import CongruentSplitPrimeTower
import CubicTowerAlternative

/-! Quadratic resolvents that connect two certified rational prime twists. -/
namespace DyadicDescent
open WeierstrassCurve

private abbrev splitCurve (p : ℕ) := descentModel (-6*(p : ℚ)) ((p : ℚ)^2)

private noncomputable abbrev fieldAlgebra {F : Type} [Field F] (L : IntermediateField F (AlgebraicClosure F)) :
    Algebra F L := inferInstance

set_option maxHeartbeats 1600000 in
theorem prime_pair_resolvent_no_tower (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : TwistCertificate.DescentPrime p) (hq : TwistCertificate.DescentPrime q)
    (Q : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField Q]
    [normal : Q.fixingSubgroup.Normal] [FiniteDimensional ℚ Q] (degree : Module.finrank ℚ Q = 2)
    (v : Qˣ) (root : (v : Q)^2 = algebraMap ℚ Q ((q : ℚ)/p))
    (outside : (v : Q) ∉ Set.range (algebraMap ℚ Q)) :
    ¬ ∃ s : ℕ → ((splitCurve p).baseChange Q).tateShafarevich,
      s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, 2 • s (n+1) = s n := by
  have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let : (splitCurve p).IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    have disc : (splitCurve p).Δ = 512*(p : ℚ)^6 := by
      simp [splitCurve,descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [disc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ pn))⟩
  have eq : completedSquareTwist (splitCurve p) ((q : ℚ)/p) = splitCurve q := by
    ext <;> simp [splitCurve,completedSquareTwist,descentModel] <;> field_simp <;> ring
  let result (A : Algebra ℚ Q) := ∀ (v : Qˣ),
    (v : Q)^2 = A.algebraMap ((q : ℚ)/p) → (v : Q) ∉ Set.range A.algebraMap →
    ¬ ∃ s : ℕ → WeierstrassCurve.Affine.tateShafarevich (@WeierstrassCurve.baseChange ℚ _ (splitCurve p) Q _ A),
      s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, 2 • s (n+1) = s n
  let A := fieldAlgebra Q
  have bound : result A := by
    rintro w hw outsideW ⟨s,nz,two,half⟩
    rcases @quadratic_tower_descends_for_root ℚ Rat.instField inferInstance
      (splitCurve p) inferInstance rfl rfl Q inferInstance normal inferInstance
      degree ((q : ℚ)/p) w hw outsideW s nz two (fun n => (half n).symm)
      with ⟨r,nr,tr,hr⟩ | twist
    · exact congruent_split_prime_no_tower p hp ⟨r,nr,tr,fun n => (hr n).symm⟩
    · rw [eq] at twist
      obtain ⟨r,nr,tr,hr⟩ := twist
      exact congruent_split_prime_no_tower q hq ⟨r,nr,tr,fun n => (hr n).symm⟩
  have transport (a b : Algebra ℚ Q) : result a → result b := by
    rw [Subsingleton.elim a b]
    exact id
  exact transport A _ bound v root outside

set_option maxHeartbeats 1600000 in
theorem prime_pair_sextic_tower_growth (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : TwistCertificate.DescentPrime p) (hq : TwistCertificate.DescentPrime q)
    (Q : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField Q]
    [normal : Q.fixingSubgroup.Normal] [FiniteDimensional ℚ Q] (degree : Module.finrank ℚ Q = 2)
    (v : Qˣ) (root : (v : Q)^2 = algebraMap ℚ Q ((q : ℚ)/p))
    (outside : (v : Q) ∉ Set.range (algebraMap ℚ Q))
    (K : IntermediateField Q (AlgebraicClosure Q)) [NumberField K]
    [K.fixingSubgroup.Normal] [FiniteDimensional Q K] (cubic : Module.finrank Q K = 3) :
    let D := ((splitCurve p).baseChange Q).baseChange K
    ∀ s : ℕ → D.tateShafarevich, s 0 ≠ 0 → 2 • s 0 = 0 →
      (∀ n, 2 • s (n+1) = s n) → ∀ i : ℕ, let m := 2^(i+1)
        Nonempty ((Fin m × Fin m) ↪ {x : D.tateShafarevich //
          m • x = 0 ∧ ∃ t : ℕ → D.tateShafarevich, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n}) := by
  intro D s nz two step
  rcases cubic_tower_base_or_coherent_rank_two ((splitCurve p).baseChange Q) K cubic
    s nz two (fun n => (step n).symm) with ⟨r,nr,tr,hr⟩ | growth
  · exact (prime_pair_resolvent_no_tower p q hp hq Q degree v root outside
      ⟨r,nr,tr,fun n => (hr n).symm⟩).elim
  · exact growth

end DyadicDescent
#print axioms DyadicDescent.prime_pair_resolvent_no_tower
#print axioms DyadicDescent.prime_pair_sextic_tower_growth

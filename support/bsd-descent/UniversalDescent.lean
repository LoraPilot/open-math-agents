import TowerKummer
import TorsionFieldGrowth

/-! A criterion for universal dyadic stabilization using restriction to the full dyadic torsion field. -/
namespace DyadicDescent
open WeierstrassCurve NumberField
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

/-- The scalar 17 input (Lombardo–Tronto, Theorem 3.16
and Proposition 3.18). The arithmetic input is explicit in the theorem below. -/
def HasScalar17 (E : Affine ℚ) : Prop :=
  ∃ s : G, ∀ n : ℕ, ∀ P : X E, (2^(n+1) : ℕ) • P = 0 →
    (X E).ρ s P = P + (16 : ℕ) • P

/-- For each compatible system satisfying the local division conditions, some
level has bounded restriction to the torsion field after a global Kummer correction.
Level n+4 has coefficient group E[2^(n+5)]. -/
def BoundedKummerRestriction (E : Affine ℚ) : Prop :=
  ∀ c : ℕ → G → X E, (∀ n, Continuous (c n)) →
    (∀ n g h, c n (g*h) = c n g + (X E).ρ g (c n h)) →
    (∀ n g, (2^(n+1) : ℕ) • c n g = 0) → (∀ n g, 2 • c (n+1) g = c n g) →
    (∀ n (v : InfinitePlace ℚ), LocalDivision E v.Completion (2^(n+1)) (c n)) →
    (∀ n (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
      LocalDivision E (v.adicCompletion ℚ) (2^(n+1)) (c n)) →
    ∃ (n : ℕ) (Q : X E),
      (∀ g : G, (X E).ρ g ((2^(n+5) : ℕ) • Q) = (2^(n+5) : ℕ) • Q) ∧
      ∀ k : G, (∀ j (P : X E), (2^(j+1) : ℕ) • P = 0 → (X E).ρ k P = P) →
        (2^n : ℕ) • (c (n+4) k - ((X E).ρ k Q - Q)) = 0

theorem no_tower_of_bounded_restriction (E : Affine ℚ) [E.IsElliptic]
    (scalar : HasScalar17 E) (bound : BoundedKummerRestriction E) :
    ¬ ∃ s : ℕ → E.tateShafarevich, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ n, 2 • s (n+1) = s n := by
  rintro ⟨s,hn,hb,hs⟩
  obtain ⟨c,cont,mul,tors,step,inf,fin,h⟩ := tower_kummer_obstruction E s hn hb hs
  obtain ⟨n,Q,hQ,contra⟩ := bound c cont mul tors step inf fin
  have down (j : ℕ) (g : G) : (2^j : ℕ) • c j g = c 0 g := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,mul_smul,step,ih]
  obtain ⟨σ,hσ⟩ := scalar
  have np : ¬ ∃ P : X E, ∀ g, (16 : ℕ) • ((2^n : ℕ) • c (n+4) g) = (X E).ρ g P - P := by
    rintro ⟨P,hP⟩
    apply h
    refine ⟨P,fun g => ?_⟩
    rw [← down (n+4) g,pow_add,mul_comm (2^n),mul_smul]
    exact hP g
  obtain ⟨g,hnk⟩ := growth_modulo_global_division (X E) (c (n+4)) (2^(n+5)) (2^n) 16
    (mul _) (tors _) σ (hσ _) np Q hQ
  exact hnk (contra _ (fun j => commutator_fixes_torsion (X E) _ 16 g σ (hσ j)))

/-- Registered H2 follows from the scalar input and bounded restriction for
each rational elliptic curve, using the merged finiteness of Sha[2]. -/
theorem universal_h2_of_bounded_restriction
    (scalar : ∀ E : Affine ℚ, E.IsElliptic → HasScalar17 E)
    (bound : ∀ E : Affine ℚ, E.IsElliptic → BoundedKummerRestriction E) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.main OMA.solution
  intro E hE
  exact no_tower_of_bounded_restriction E (scalar E hE) (bound E hE)

end DyadicDescent
#print axioms DyadicDescent.universal_h2_of_bounded_restriction

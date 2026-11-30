import CompatibleCocycles
import MergedShaTwo

/-! MergedShaTwo is the unmodified merged proof
`proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H1.lean` compiled under that module name. -/

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve NumberField CategoryTheory
open BSDResearch BSDResearch.TwoDescent
open scoped Classical

theorem geometric_half {K : Type} [Field K] [NumberField K] (E : Affine K) [E.IsElliptic] :
    ∀ P : E.galoisRepresentation, ∃ Q : E.galoisRepresentation, Q+Q=P := by
  let C := AlgebraicClosure K
  change ∀ P : (E.baseChange C).Point, ∃ Q : (E.baseChange C).Point, Q+Q=P
  have h2 : (2 : C) ≠ 0 := by exact two_ne_zero
  obtain ⟨e₁,e₂,e₃,he⟩ := exists_twoDivRoots E (A := C) h2
  have hd : (E.baseChange C).Δ ≠ 0 := by
    rw [bc_Δ]; exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by rintro rfl; apply hd; rw [he.Δ_eq]; ring
  have h13 : e₁ ≠ e₃ := by rintro rfl; apply hd; rw [he.Δ_eq]; ring
  have h23 : e₂ ≠ e₃ := by rintro rfl; apply hd; rw [he.Δ_eq]; ring
  intro P
  obtain ⟨Q,h⟩ := exists_two_nsmul_eq he h2 h12 h13 h23 P
  exact ⟨Q,by simpa only [two_nsmul] using h⟩

private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

/-- At each place the finite-level cocycle comes from dividing a point fixed
by the local Galois action. The division point itself need not be fixed. -/
def LocalDivision (E : Affine ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (m : ℕ) (c : G → X E) : Prop :=
  let r := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  ∃ Q : X E, ∀ σ : Field.absoluteGaloisGroup K,
    c (r σ) = (X E).ρ (r σ) Q - Q ∧ (X E).ρ (r σ) (m • Q) = m • Q

private theorem local_division (E : Affine ℚ) (K : Type) [Field K] [Algebra ℚ K]
    (m : ℕ) (z : cocycles (X E) 1) (hm : ∀ σ, m • DescentPrincipal.inhom _ z σ = 0)
    (h : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
      (𝟙 _) 1).hom (π (X E) 1 z) = 0) :
    LocalDivision E K m (DescentPrincipal.inhom _ z) := by
  let r := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero r z h
  refine ⟨Q,fun σ => ⟨hQ σ,?_⟩⟩
  have e := hm (r σ)
  rw [hQ σ,nsmul_sub,sub_eq_zero] at e
  exact (map_nsmul _ _ _).trans e

/-- A tower in registered Sha gives one compatible sequence of locally Kummer
cocycles. Its bottom cannot be a global coboundary when the bottom class is nonzero. -/
theorem tower_kummer_obstruction (E : Affine ℚ) [E.IsElliptic]
    (s : ℕ → E.tateShafarevich) (nonzero : s 0 ≠ 0) (bot : 2 • s 0 = 0)
    (step : ∀ n, 2 • s (n+1) = s n) :
    ∃ c : ℕ → G → X E,
      (∀ n, Continuous (c n)) ∧
      (∀ n g h, c n (g*h) = c n g + (X E).ρ g (c n h)) ∧
      (∀ n g, (2^(n+1) : ℕ) • c n g = 0) ∧ (∀ n g, 2 • c (n+1) g = c n g) ∧
      (∀ n (v : InfinitePlace ℚ), LocalDivision E v.Completion (2^(n+1)) (c n)) ∧
      (∀ n (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)),
        LocalDivision E (v.adicCompletion ℚ) (2^(n+1)) (c n)) ∧
      ¬ ∃ Q : X E, ∀ g, c 0 g = (X E).ρ g Q - Q := by
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s bot step
  refine ⟨fun n => DescentPrincipal.inhom _ (z n),fun n => DescentPrincipal.continuous_inhom _,
    fun n => DescentPrincipal.inhom_mul _,tors,compat,?_,?_,?_⟩
  · intro n v
    apply local_division _ _ _ _ (tors n)
    rw [rep]
    exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp (s n).property.1 v
  · intro n v
    apply local_division _ _ _ _ (tors n)
    rw [rep]
    exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp (s n).property.2 v
  · rintro ⟨Q,hQ⟩
    apply nonzero
    apply Subtype.ext
    exact (rep 0).symm.trans (DescentPrincipal.π_eq_zero_of_inhom _ Q hQ)

end DyadicDescent
#print axioms DyadicDescent.tower_kummer_obstruction

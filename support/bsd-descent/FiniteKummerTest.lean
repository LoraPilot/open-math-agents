import UniversalDescent
import FiniteSelmerCocycles

/-! Finite detection of the torsion-field Kummer obstruction at level 32. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

def FixesDyadicTorsion (E : Affine ℚ) (g : G) : Prop :=
  ∀ n (P : X E), (2^(n+1) : ℕ) • P = 0 → (X E).ρ g P = P

/-- A single finite list of automorphisms tests the restriction of every level-32
locally trivial cocycle to the full dyadic torsion field. -/
theorem finite_restriction_test (E : Affine ℚ) [E.IsElliptic] :
    ∃ W : Finset G, (∀ g ∈ W, FixesDyadicTorsion E g) ∧
      ∀ c : selmerCocycles E, (32 : ℕ) • c = 0 → (∀ g ∈ W, c.val g = 0) →
        ∀ g, FixesDyadicTorsion E g → c.val g = 0 := by
  classical
  let D := {c : selmerCocycles E // (32 : ℕ) • c = 0}
  have : Finite D := Set.finite_coe_iff.mpr (finite_selmer_level E 5)
  let B := {c : D // ∃ g, FixesDyadicTorsion E g ∧ c.val.val g ≠ 0}
  let := Fintype.ofFinite B
  let witness (c : B) := c.property.choose
  refine ⟨Finset.univ.image witness,?_,?_⟩
  · intro g hg
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hg
    exact c.property.choose_spec.1
  · intro c hc hW g hg
    by_contra hn
    let b : B := ⟨⟨c,hc⟩,g,hg,hn⟩
    exact b.property.choose_spec.2 (hW (witness b) (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))

/-- A finite-level sufficient certificate: at one depth every locally trivial
torsion cocycle, projected to level 32 and evaluated on W, agrees there with
division of a globally fixed point. -/
def PassesFiniteKummerTest (E : Affine ℚ) (W : Finset G) : Prop :=
  ∃ n : ℕ, ∀ c : selmerCocycles E, (2^(n+5) : ℕ) • c = 0 →
    ∃ Q : X E, (∀ g : G, (X E).ρ g ((32 : ℕ) • Q) = (32 : ℕ) • Q) ∧
      ∀ g ∈ W, (2^n : ℕ) • c.val g = (X E).ρ g Q - Q

theorem finite_test_implies_stabilization (E : Affine ℚ) [E.IsElliptic] (scalar : HasScalar17 E) :
    ∃ W : Finset G, (∀ g ∈ W, FixesDyadicTorsion E g) ∧
      (PassesFiniteKummerTest E W →
        ∃ N : ℕ, ∀ n ≥ N, Nat.card {S : E.tateShafarevich // (2^n : ℕ) • S = 0} ≠ 0 ∧
          Nat.card {S : E.tateShafarevich // (2^(n+1) : ℕ) • S = 0} =
          Nat.card {S : E.tateShafarevich // (2^n : ℕ) • S = 0}) := by
  obtain ⟨W,hW,detect⟩ := finite_restriction_test E
  refine ⟨W,hW,?_⟩
  rintro ⟨n,test⟩
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.stationary_of_finite_of_no_tower
    (Set.finite_coe_iff.mp (OMA.solution E))
  rintro ⟨s,hne,hbot,hstep⟩
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s hbot hstep
  let c (j : ℕ) := DescentPrincipal.inhom _ (z j)
  have mem (j) : c j ∈ selmerCocycles E :=
    (mem_selmerCocycles E _).mpr ⟨z j,(rep j).symm ▸ (s j).property,rfl⟩
  have down (j k : ℕ) (g : G) : (2^j : ℕ) • c (k+j) g = c k g := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,mul_smul]; exact (congrArg ((2^j : ℕ) • ·) (compat (k+j) g)).trans ih
  let v : selmerCocycles E := ⟨c (4+n),mem _⟩
  obtain ⟨Q,hQ,hv⟩ := test v (by
    apply Subtype.ext; funext g
    change (2^(n+5) : ℕ) • c (4+n) g = 0
    simpa only [show n+5=4+n+1 by omega] using tors (4+n) g)
  obtain ⟨w,hw,hwg⟩ := IsogenyFiber.subtract_principal E (z 4) Q
  let diff : selmerCocycles E := ⟨DescentPrincipal.inhom _ w,
    (mem_selmerCocycles E _).mpr ⟨w,(hw.trans (rep 4)).symm ▸ (s 4).property,rfl⟩⟩
  have val (g : G) : diff.val g = c 4 g - ((X E).ρ g Q - Q) := hwg g
  have vanish := detect diff (by
    apply Subtype.ext; funext g
    change (32 : ℕ) • diff.val g = 0
    rw [val,nsmul_sub,nsmul_sub,← map_nsmul,hQ,sub_self,sub_zero]
    exact tors 4 g) (fun g hg => by
      rw [val,← down n 4 g]; exact sub_eq_zero.mpr (hv g hg))
  have np : ¬ ∃ P : X E, ∀ g, (16 : ℕ) • ((1 : ℕ) • c 4 g) = (X E).ρ g P - P := by
    rintro ⟨P,hP⟩
    apply hne; apply Subtype.ext
    apply (rep 0).symm.trans
    apply DescentPrincipal.π_eq_zero_of_inhom _ P
    intro g
    exact (down 4 0 g).symm.trans (by change (16 : ℕ) • c 4 g = _; simpa only [one_smul] using hP g)
  obtain ⟨σ,hσ⟩ := scalar
  obtain ⟨g,ex⟩ := growth_modulo_global_division (X E) (c 4) 32 1 16
    (DescentPrincipal.inhom_mul _) (tors 4) σ (hσ 4) np Q hQ
  apply ex
  rw [one_smul,← val]
  exact vanish _ (fun j => commutator_fixes_torsion (X E) _ 16 g σ (hσ j))

end DyadicDescent
#print axioms DyadicDescent.finite_test_implies_stabilization

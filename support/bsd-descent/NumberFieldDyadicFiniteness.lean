import MergedShaTwo
import OddShaDetection
import TowerSplitting
import Mathlib.Data.Set.Card

/-! Over a number field the registered no-tower condition is equivalent
to finiteness of the entire two-primary subgroup of Sha. -/
namespace DyadicDescent
open WeierstrassCurve
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

theorem numberField_no_tower_iff_finite {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] :
    (¬ ∃ s : ℕ → E.tateShafarevich, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧
      ∀ n, 2 • s (n+1) = s n) ↔
      {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite := by
  let L (n : ℕ) := {x : E.tateShafarevich | (2^n : ℕ) • x = 0}
  have fin := Set.finite_coe_iff.mp
    (BSDResearch.ShaBridge.finite_registry_torsion_of_explicit E 2 (BSDResearch.finite_shaMultiple_two E))
  have mono {i j : ℕ} (h : i ≤ j) : L i ⊆ L j := fun _ hx => pow_smul_eq_zero_of_le h hx
  constructor
  · intro noTower
    obtain ⟨N,stationary⟩ := stationary_of_finite_of_no_tower fin noTower
    have same (k : ℕ) : L (N+k) = L N := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := (stationary (N+k) (by omega)).2
        have eq := Set.eq_of_subset_of_ncard_le (mono (Nat.le_succ (N+k)))
          (show (L (N+k+1)).ncard ≤ (L (N+k)).ncard from h.le) (layer_finite fin _)
        exact eq.symm.trans ih
    apply (layer_finite fin N).subset
    rintro x ⟨n,hn⟩
    change x ∈ L N
    rw [←same n]
    exact mono (show n ≤ N+n by omega) hn
  · intro finite ⟨s,nz,two,step⟩
    let D := {x : E.tateShafarevich // ∃ n : ℕ, (2^n : ℕ) • x = 0}
    have : Finite D := Set.finite_coe_iff.mpr finite
    have ord := TowerSplitting.level_order s nz two step
    let f (n : ℕ) : D := ⟨s n,n+1,by rw [←ord,addOrderOf_nsmul_eq_zero]⟩
    obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h := congrArg (fun x : D => addOrderOf x.val) eq
    change addOrderOf (s i) = addOrderOf (s j) at h
    rw [ord,ord] at h
    exact ne (by have := (Nat.pow_right_injective (by decide : 1 < 2)) h; omega)


/-- Two-primary finiteness descends through a finite extension, including
extensions of even degree where restriction can kill the bottom class. -/
theorem dyadic_finiteness_of_baseChange {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]
    (E : Affine F) [E.IsElliptic]
    (fin : {x : (E.baseChange K).tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite) :
    {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite := by
  letI : (E.baseChange K).IsElliptic := by
    change (E.map (algebraMap F K)).IsElliptic
    infer_instance
  apply (numberField_no_tower_iff_finite E).mp
  rintro ⟨s,nz,two,step⟩
  obtain ⟨j,hj,h0,hs⟩ := tower_survives_numberField E K s nz two step
  apply (numberField_no_tower_iff_finite (E.baseChange K)).mpr fin
  exact ⟨fun n => numberFieldShaRestriction E K (s (j+n)),by simpa using hj,by simpa using h0,hs⟩

end DyadicDescent
#print axioms DyadicDescent.numberField_no_tower_iff_finite
#print axioms DyadicDescent.dyadic_finiteness_of_baseChange

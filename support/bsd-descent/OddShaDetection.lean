import NumberFieldShaRestriction
import RelativeRestrictionDegree

/-! Odd-degree base change detects dyadic Sha classes. -/

namespace DyadicDescent
open CategoryTheory TopRep WeierstrassCurve ContinuousCohomology

theorem degree_kills_sha_restriction_kernel {F : Type} [Field F] [NumberField F] (E : Affine F) (K : Type) [Field K]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] (S : E.tateShafarevich) (kill : numberFieldShaRestriction E K S = 0) :
    Module.finrank F K • S = 0 := by
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation S.val
  let φ := Field.absoluteGaloisGroup.map (algebraMap F K)
  let X := res φ.toMonoidHom E.galoisRepresentation
  let f := numberFieldCoefficientHom E K
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let w := cocyclesMap φ (X := E.galoisRepresentation) (𝟙 X) 1 z
  have zero : π _ 1 (cocyclesMap i f 1 w) = 0 := by
    apply (ConcreteCategory.congr_hom (π_map i f 1) w).symm.trans
    change (ContinuousCohomology.map i f 1).hom (π X 1 w) = 0
    rw [show π X 1 w = _ from (DescentPrincipal.map_π φ z).symm, rep]
    exact congrArg (fun x : (E.baseChange K).tateShafarevich => x.val) kill
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ zero
  let e := (exists_numberField_coefficient_equiv E K).choose
  obtain ⟨P,hP⟩ := e.surjective Q
  apply Subtype.ext
  change Module.finrank F K • S.val = 0
  rw [← rep]
  apply relative_degree_kills_restriction E z
  rw [DescentPrincipal.map_π]
  apply DescentPrincipal.π_eq_zero_of_inhom w (P : X)
  intro g
  apply e.injective
  change e (DescentPrincipal.inhom X w g) = e (E.galoisRepresentation.ρ (φ g) P - P)
  rw [map_sub,(exists_numberField_coefficient_equiv E K).choose_spec,hP]
  have h := (IsogenyFiber.inhom_map f w g).symm.trans (hQ g)
  change e (DescentPrincipal.inhom X w g) = _ at h
  exact h

theorem odd_sha_restriction_ne_zero {F : Type} [Field F] [NumberField F] (E : Affine F) [E.IsElliptic] (K : Type) [Field K]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] (odd : ¬ 2 ∣ Module.finrank F K) (n : ℕ) (S : E.tateShafarevich)
    (tors : (2^n : ℕ) • S = 0) (nz : S ≠ 0) : numberFieldShaRestriction E K S ≠ 0 := by
  intro kill
  have h := degree_kills_sha_restriction_kernel E K S kill
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
  rw [(Nat.prime_two.coprime_pow_of_not_dvd odd).gcd_eq_one] at dvd
  exact nz (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd)

/-- Over any number field the first surviving restricted level begins a dyadic tower. -/
theorem tower_survives_numberField {F : Type} [Field F] [NumberField F] (E : Affine F) (K : Type) [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]
    (s : ℕ → E.tateShafarevich) (nz : s 0 ≠ 0) (bot : (2 : ℕ) • s 0 = 0)
    (step : ∀ i, (2 : ℕ) • s (i+1) = s i) :
    ∃ j : ℕ, let r := numberFieldShaRestriction E K
      r (s j) ≠ 0 ∧ (2 : ℕ) • r (s j) = 0 ∧
      ∀ i : ℕ, (2 : ℕ) • r (s (j+i+1)) = r (s (j+i)) := by
  classical
  let r := numberFieldShaRestriction E K
  obtain ⟨k,u,⟨b,hb⟩,deg⟩ := Nat.exists_eq_two_pow_mul_odd
    (Module.finrank_pos (R := F) (M := K)).ne'
  have down (i : ℕ) : (2^i : ℕ) • s i = s 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,mul_smul,step,ih]
  have survives : ∃ i, r (s i) ≠ 0 := by
    refine ⟨k,fun h => nz ?_⟩
    have h' := degree_kills_sha_restriction_kernel E K (s k) h
    rwa [deg,mul_comm,mul_smul,down,hb,add_smul,one_smul,mul_comm 2 b,
      mul_smul,bot,smul_zero,zero_add] at h'
  refine ⟨Nat.find survives,Nat.find_spec survives,?_,fun i => ?_⟩
  · cases eq : Nat.find survives with
    | zero => rw [←map_nsmul,bot,map_zero]
    | succ j =>
      rw [←map_nsmul,step]
      exact Classical.not_not.mp (Nat.find_min survives (show j < Nat.find survives by omega))
  · rw [←map_nsmul,step]

/-- A quadratic extension can erase at most the bottom class of a Sha tower. -/
theorem quadratic_sha_tower_survives {F K : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]
    (degree : Module.finrank F K = 2) (E : Affine F) (s : ℕ → E.tateShafarevich)
    (nz : s 0 ≠ 0) (bot : 2 • s 0 = 0) (step : ∀ i, 2 • s (i+1) = s i) :
    let r := numberFieldShaRestriction E K
    ∃ j ≤ 1, r (s j) ≠ 0 ∧ 2 • r (s j) = 0 ∧
      ∀ i : ℕ, 2 • r (s (j+i+1)) = r (s (j+i)) := by
  intro r
  have halves (i : ℕ) : 2 • r (s (i+1)) = r (s i) := by rw [←map_nsmul,step]
  by_cases h : r (s 0) = 0
  · refine ⟨1,by decide,fun kill => nz ?_,(halves 0).trans h,fun i => halves (1+i)⟩
    have ann := degree_kills_sha_restriction_kernel E K (s 1) kill
    rwa [degree,show 2 • s 1 = s 0 from step 0] at ann
  · exact ⟨0,by decide,h,by rw [←map_nsmul,bot,map_zero],fun i => halves (0+i)⟩

end DyadicDescent
#print axioms DyadicDescent.tower_survives_numberField
#print axioms DyadicDescent.odd_sha_restriction_ne_zero
#print axioms DyadicDescent.quadratic_sha_tower_survives

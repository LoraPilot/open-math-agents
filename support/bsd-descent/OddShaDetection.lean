import NumberFieldShaRestriction

/-! Odd-degree base change detects dyadic Sha classes. -/

namespace DyadicDescent
open CategoryTheory TopRep WeierstrassCurve ContinuousCohomology

theorem degree_kills_sha_restriction_kernel (E : Affine ℚ) (K : Type) [Field K]
    [NumberField K] (S : E.tateShafarevich) (kill : numberFieldShaRestriction E K S = 0) :
    Module.finrank ℚ K • S = 0 := by
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation S.val
  let c : selmerCocycles E := ⟨DescentPrincipal.inhom _ z,
    (mem_selmerCocycles E _).mpr ⟨z,rep.symm ▸ S.property,rfl⟩⟩
  have hc : cocycleProjection E c = S := Subtype.ext ((projection_spec E c z rfl).trans rep)
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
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
  have idx : φ.toMonoidHom.range.index = Module.finrank ℚ K := absolute_restriction_index
  let : Finite (Field.absoluteGaloisGroup ℚ ⧸ φ.toMonoidHom.range) :=
    Nat.finite_of_card_ne_zero (show φ.toMonoidHom.range.index ≠ 0 by
      rw [idx]
      exact Module.finrank_pos.ne')
  rw [←idx,←hc]
  apply index_kills_principal_restriction E c φ.toMonoidHom.range P
  rintro _ ⟨g,rfl⟩
  change c.val (φ g) = E.galoisRepresentation.ρ (φ g) P - P
  apply e.injective
  rw [map_sub,(exists_numberField_coefficient_equiv E K).choose_spec,hP]
  have h := (IsogenyFiber.inhom_map f w g).symm.trans (hQ g)
  change e (DescentPrincipal.inhom X w g) = _ at h
  exact (congrArg e (DescentPrincipal.inhom_cocyclesMap φ z g)).symm.trans h

theorem odd_sha_restriction_ne_zero (E : Affine ℚ) [E.IsElliptic] (K : Type) [Field K]
    [NumberField K] (odd : ¬ 2 ∣ Module.finrank ℚ K) (n : ℕ) (S : E.tateShafarevich)
    (tors : (2^n : ℕ) • S = 0) (nz : S ≠ 0) : numberFieldShaRestriction E K S ≠ 0 := by
  intro kill
  have h := degree_kills_sha_restriction_kernel E K S kill
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
  rw [(Nat.prime_two.coprime_pow_of_not_dvd odd).gcd_eq_one] at dvd
  exact nz (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd)

/-- Over any number field the first surviving restricted level begins a dyadic tower. -/
theorem tower_survives_numberField (E : Affine ℚ) (K : Type) [Field K] [NumberField K]
    (s : ℕ → E.tateShafarevich) (nz : s 0 ≠ 0) (bot : (2 : ℕ) • s 0 = 0)
    (step : ∀ i, (2 : ℕ) • s (i+1) = s i) :
    ∃ j : ℕ, let r := numberFieldShaRestriction E K
      r (s j) ≠ 0 ∧ (2 : ℕ) • r (s j) = 0 ∧
      ∀ i : ℕ, (2 : ℕ) • r (s (j+i+1)) = r (s (j+i)) := by
  classical
  let r := numberFieldShaRestriction E K
  obtain ⟨k,u,⟨b,hb⟩,deg⟩ := Nat.exists_eq_two_pow_mul_odd
    (Module.finrank_pos (R := ℚ) (M := K)).ne'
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

end DyadicDescent
#print axioms DyadicDescent.tower_survives_numberField
#print axioms DyadicDescent.odd_sha_restriction_ne_zero

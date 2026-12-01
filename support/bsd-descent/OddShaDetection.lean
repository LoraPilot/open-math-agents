import NumberFieldShaRestriction

/-! Odd-degree base change detects dyadic Sha classes. -/

namespace DyadicDescent
open CategoryTheory TopRep WeierstrassCurve ContinuousCohomology

theorem odd_sha_restriction_ne_zero (E : Affine ℚ) [E.IsElliptic] (K : Type) [Field K]
    [NumberField K] (odd : ¬ 2 ∣ Module.finrank ℚ K) (n : ℕ) (S : E.tateShafarevich)
    (tors : (2^n : ℕ) • S = 0) (nz : S ≠ 0) : numberFieldShaRestriction E K S ≠ 0 := by
  intro kill
  obtain ⟨c,_,hc⟩ := projection_dyadic_surjective E n S tors
  obtain ⟨z,_,hz⟩ := (mem_selmerCocycles E _).mp c.property
  have rep := (projection_spec E c z hz).symm
  rw [hc] at rep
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
  apply nonprincipal_after_odd_restriction E c K odd n (hc ▸ tors) (hc ▸ nz)
  refine ⟨P,fun g => e.injective ?_⟩
  rw [map_sub,(exists_numberField_coefficient_equiv E K).choose_spec,hP]
  have h := (IsogenyFiber.inhom_map f w g).symm.trans (hQ g)
  change e (DescentPrincipal.inhom X w g) = _ at h
  exact (congrArg e ((DescentPrincipal.inhom_cocyclesMap φ z g).trans (congrFun hz (φ g)))).symm.trans h

end DyadicDescent
#print axioms DyadicDescent.odd_sha_restriction_ne_zero

import TowerKummer

/-! Finiteness and a common splitting field for the actual locally trivial
torsion-valued cocycles, before quotienting by coboundaries. -/

namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve
open scoped Classical Topology

variable {K : Type} [Field K] [NumberField K]
private abbrev G (K : Type) [Field K] := Field.absoluteGaloisGroup K
private noncomputable abbrev X (E : Affine K) := E.galoisRepresentation

noncomputable def selmerCocycles (E : Affine K) : AddSubgroup (G K → X E) :=
  let f : cocycles (X E) 1 →+ (G K → X E) :=
    { toFun := DescentPrincipal.inhom _
      map_zero' := by ext g; unfold DescentPrincipal.inhom; rw [map_zero]; rfl
      map_add' := fun z w => by ext g; unfold DescentPrincipal.inhom; rw [map_add]; rfl }
  (E.tateShafarevich.comap (π (X E) 1).hom.toAddMonoidHom).map f

theorem mem_selmerCocycles (E : Affine K) (c : G K → X E) :
    c ∈ selmerCocycles E ↔ ∃ z : cocycles (X E) 1, π _ 1 z ∈ E.tateShafarevich ∧
      DescentPrincipal.inhom _ z = c := Iff.rfl

private theorem selmer_two_finite (E : Affine K) [E.IsElliptic] :
    {c : selmerCocycles E | 2 • c = 0}.Finite := by
  obtain ⟨N,hN,split⟩ := BSDResearch.exists_common_splitting_field E
  let : FiniteDimensional K N := hN
  let : Finite (G K ⧸ N.fixingSubgroup) := Nat.finite_of_card_ne_zero (by
    change N.fixingSubgroup.index ≠ 0
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne')
  obtain ⟨u,v,w,roots⟩ := BSDResearch.exists_twoDivRoots E (A := AlgebraicClosure K) two_ne_zero
  let : Finite {P : X E // 2 • P = 0} := Set.finite_coe_iff.mpr (BSDResearch.finite_two_torsion roots two_ne_zero)
  let D := {c : selmerCocycles E // 2 • c = 0}
  have tors (d : D) (g : G K) : 2 • d.val.val g = 0 := congrArg (fun f : selmerCocycles E => f.val g) d.property
  have key (d : D) (g : G K) :
      d.val.val (QuotientGroup.mk g : G K ⧸ N.fixingSubgroup).out = d.val.val g := by
    obtain ⟨z,hz,rep⟩ := (mem_selmerCocycles E _).mp d.val.property
    let c := BSDResearch.ShaBridge.toCocycle E z hz
    have agree (k : G K) : c.val k = d.val.val k := congrFun rep k
    have killed (k : G K) : 2 • c.val k = 0 := by rw [agree]; exact tors d k
    obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul N.fixingSubgroup g
    have e := c.property.2.1 g k.val
    rw [split c killed k.val k.property,map_zero,add_zero] at e
    exact (agree _).symm.trans (((congrArg c.val hk).trans e).trans (agree g))
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (β := G K ⧸ N.fixingSubgroup → {P : X E // 2 • P = 0})
    (fun (d : D) q => ⟨d.val.val q.out,tors d q.out⟩)
  intro d e eq
  apply Subtype.ext; apply Subtype.ext; funext g
  rw [← key d g,← key e g]
  exact congrArg Subtype.val (congrFun eq _)

theorem finite_selmer_level (E : Affine K) [E.IsElliptic] (n : ℕ) :
    {c : selmerCocycles E | (2^n : ℕ) • c = 0}.Finite :=
  OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite (selmer_two_finite E) n

theorem common_dyadic_splitting_field (E : Affine K) [E.IsElliptic] (n : ℕ) :
    ∃ N : IntermediateField K (AlgebraicClosure K), FiniteDimensional K N ∧ Normal K N ∧
      ∀ c : selmerCocycles E, (2^n : ℕ) • c = 0 → ∀ g ∈ N.fixingSubgroup, c.val g = 0 := by
  let D := {c : selmerCocycles E // (2^n : ℕ) • c = 0}
  let : Finite D := Set.finite_coe_iff.mpr (finite_selmer_level E n)
  let U : Set (G K) := ⋂ d : D, {g | d.val.val g = 0}
  have zero (d : D) : d.val.val 1 = 0 := by
    obtain ⟨z,_,rfl'⟩ := (mem_selmerCocycles E _).mp d.val.property
    rw [← rfl']
    have h := DescentPrincipal.inhom_mul z 1 1
    simpa using h
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro d
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp d.val.property
    rw [← rep]
    have : DiscreteTopology (X E) := ⟨rfl⟩
    exact (isOpen_discrete ({0} : Set (X E))).preimage (DescentPrincipal.continuous_inhom z)
  obtain ⟨N,hN,normal,sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ U).mp
    (op.mem_nhds (Set.mem_iInter.mpr zero))
  exact ⟨N,hN,normal,fun c hc g hg => Set.mem_iInter.mp (sub hg) ⟨c,hc⟩⟩

end DyadicDescent
#print axioms DyadicDescent.common_dyadic_splitting_field

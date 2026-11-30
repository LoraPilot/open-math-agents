import FiniteRestrictionQuotient

/-! The finite restriction quotient cuts out an open subgroup in the absolute Galois group. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem torsionLevelKernel_isOpen (E : Affine ℚ) [E.IsElliptic] (m : ℕ) :
    IsOpen (torsionLevelKernel E m : Set G) := by
  obtain ⟨_,_,_,roots⟩ := BSDResearch.exists_twoDivRoots E (A := AlgebraicClosure ℚ) two_ne_zero
  have two : {P : X E | 2 • P=0}.Finite := BSDResearch.finite_two_torsion roots two_ne_zero
  let T := {P : X E // (2^m : ℕ) • P=0}
  let : Finite T := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite two m)
  have eq : (torsionLevelKernel E m : Set G) = ⋂ P : T, {g : G | (X E).ρ g P.val=P.val} := by
    ext g
    simp only [Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun h P => h P.val P.property,fun h P hp => h ⟨P,hp⟩⟩
  rw [eq]
  let : DiscreteTopology (X E) := ⟨rfl⟩
  exact isOpen_iInter_of_finite fun P =>
    (isOpen_discrete ({P.val} : Set (X E))).preimage (IsogenyFiber.orbit_continuous E P.val)

theorem restriction_kernel_isOpen (E : Affine ℚ) [E.IsElliptic] (m : ℕ)
    (c : G → X E) (cont : Continuous c)
    (f : torsionLevelKernel E m →* Multiplicative (X E)) (eq : ∀ k, (f k).toAdd=c k) :
    IsOpen (f.ker.map (torsionLevelKernel E m).subtype : Set G) := by
  let : DiscreteTopology (X E) := ⟨rfl⟩
  have cut : (f.ker.map (torsionLevelKernel E m).subtype : Set G) =
      (torsionLevelKernel E m : Set G) ∩ c ⁻¹' {0} := by
    ext g
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.property,(eq k).symm.trans (show (f k).toAdd=0 from hk)⟩
    · rintro ⟨hg,hc⟩
      exact ⟨⟨g,hg⟩,show (f ⟨g,hg⟩).toAdd=0 from (eq _).trans hc,rfl⟩
  exact cut ▸ (torsionLevelKernel_isOpen E m).inter ((isOpen_discrete _).preimage cont)

end DyadicDescent
#print axioms DyadicDescent.restriction_kernel_isOpen

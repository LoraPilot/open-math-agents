import SelmerCount

/-! Finite-layer Kummer counts in the native continuous cochain complex. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

private theorem inhom_inj (E : Affine ℚ) : Function.Injective (DescentPrincipal.inhom (X E)) := by
  intro z w h
  apply DescentPrincipal.iCycles_injective
  apply Subtype.ext
  ext g k
  rw [DescentPrincipal.cochain_eq,DescentPrincipal.cochain_eq,h]

private noncomputable def rawEquiv (E : Affine ℚ) (m : ℕ) :
    {z : cocycles (X E) 1 // π _ 1 z ∈ E.tateShafarevich ∧ m • z=0} ≃
    {c : selmerCocycles E // m • c=0} := by
  let f (z : {z : cocycles (X E) 1 // π _ 1 z ∈ E.tateShafarevich ∧ m • z=0}) : selmerCocycles E :=
    ⟨_,(mem_selmerCocycles E _).mpr ⟨z.val,z.property.1,rfl⟩⟩
  have zero (g) : DescentPrincipal.inhom (X E) 0 g=0 := by
    unfold DescentPrincipal.inhom; rw [map_zero]; rfl
  let F (z) : {c : selmerCocycles E // m • c=0} := ⟨f z,by
    apply Subtype.ext; funext g
    change m • DescentPrincipal.inhom _ z.val g=0
    rw [← inhom_multiple,z.property.2,zero]⟩
  apply Equiv.ofBijective F
  constructor
  · intro z w h
    exact Subtype.ext (inhom_inj E (congrArg (fun c : {c : selmerCocycles E // m • c=0} => c.val.val) h))
  · rintro ⟨c,hc⟩
    obtain ⟨z,hs,rep⟩ := (mem_selmerCocycles E _).mp c.property
    have kill : m • z=0 := by
      apply inhom_inj E; funext g
      rw [inhom_multiple,zero,rep]
      exact congrArg (fun c : selmerCocycles E => c.val g) hc
    exact ⟨⟨z,hs,kill⟩,Subtype.ext (Subtype.ext rep)⟩

theorem native_cocycle_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card {z : cocycles (X E) 1 // π _ 1 z ∈ E.tateShafarevich ∧ (2^n : ℕ) • z=0} =
    Nat.card {z : cocycles (X E) 1 // π _ 1 z=0 ∧ (2 : ℕ) • z=0}^n *
      Nat.card {s : E.tateShafarevich // (2^n : ℕ) • s=0} := by
  rw [Nat.card_congr (rawEquiv E _),selmer_cocycle_count]
  congr 2
  let B := {z : cocycles (X E) 1 // π _ 1 z=0 ∧ (2 : ℕ) • z=0}
  let K := {b : (cocycleProjection E).ker // (2 : ℕ) • b=0}
  let F (z : B) : K := by
    let c : selmerCocycles E := ⟨_,(mem_selmerCocycles E _).mpr ⟨z.val,
      (by rw [z.property.1]; exact E.tateShafarevich.zero_mem),rfl⟩⟩
    have ez := projection_spec E c z.val rfl
    refine ⟨⟨c,Subtype.ext (ez.trans z.property.1)⟩,?_⟩
    apply Subtype.ext; apply Subtype.ext; funext g
    change (2:ℕ) • DescentPrincipal.inhom _ z.val g=0
    rw [← inhom_multiple,z.property.2]; unfold DescentPrincipal.inhom; rw [map_zero]; rfl
  apply (Nat.card_congr (Equiv.ofBijective F ?_)).symm
  constructor
  · intro z w eq
    exact Subtype.ext (inhom_inj E (congrArg (fun c : K => c.val.val.val) eq))
  · rintro ⟨⟨c,hc⟩,hk⟩
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
    have ez := (projection_spec E c z rep).symm.trans
      (congrArg (fun s : E.tateShafarevich => s.val) (show cocycleProjection E c=0 from hc))
    have kill : (2 : ℕ) • z=0 := by
      apply inhom_inj E; funext g
      rw [inhom_multiple,rep]
      have hz : DescentPrincipal.inhom (X E) 0 g=0 := by unfold DescentPrincipal.inhom; rw [map_zero]; rfl
      rw [hz]; exact congrArg (fun t : (cocycleProjection E).ker => t.val.val g) hk
    exact ⟨⟨z,ez,kill⟩,Subtype.ext (Subtype.ext (Subtype.ext rep))⟩

theorem finite_native_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Finite {s : E.tateShafarevich // (2^n : ℕ) • s=0} ∧
    Nat.card {z : cocycles (X E) 1 // π _ 1 z ∈ E.tateShafarevich ∧ (2^n : ℕ) • z=0} =
    Nat.card {z : cocycles (X E) 1 // π _ 1 z=0 ∧ (2 : ℕ) • z=0}^n *
      Nat.card {s : E.tateShafarevich // (2^n : ℕ) • s=0} := by
  refine ⟨?_,native_cocycle_count E n⟩
  exact Set.finite_coe_iff.mpr (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
    (Set.finite_coe_iff.mp (OMA.solution E)) n)

end DyadicDescent
#print axioms DyadicDescent.native_cocycle_count
#print axioms DyadicDescent.finite_native_count

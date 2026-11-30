import SplitTowerImage

/-! Restriction of a finite-layer cocycle gives an abelian quotient of the torsion-field group. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem finite_restriction_quotient (E : Affine ℚ) [E.IsElliptic] (K : Subgroup G)
    (c : G → X E) (n m : ℕ) (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (tors : ∀ g, (2^m : ℕ) • c g=0)
    (fixed : ∀ k ∈ K, ∀ P : X E, (2^m : ℕ) • P=0 → (X E).ρ k P=P)
    (hit : ∀ P : X E, (2^n : ℕ) • P=0 → ∃ k ∈ K, c k=P) :
    ∃ f : K →* Multiplicative (X E), (∀ k, (f k).toAdd=c k) ∧ Finite f.range ∧
      Nat.card {P : X E // (2^n : ℕ) • P=0} ≤ f.ker.index := by
  let f : K →* Multiplicative (X E) := {
    toFun := fun k => Multiplicative.ofAdd (c k)
    map_one' := by
      change c 1=0
      have h := mul 1 1
      rw [one_mul,fixed _ K.one_mem _ (tors 1)] at h
      exact add_eq_left.mp h.symm
    map_mul' := by
      rintro ⟨k,hk⟩ ⟨l,_⟩
      change c (k*l)=c k+c l
      rw [mul,fixed _ hk _ (tors l)] }
  obtain ⟨_,_,_,roots⟩ := BSDResearch.exists_twoDivRoots E (A := AlgebraicClosure ℚ) two_ne_zero
  have htwo : {P : X E | 2 • P=0}.Finite := BSDResearch.finite_two_torsion roots two_ne_zero
  let : Finite {P : X E // (2^m : ℕ) • P=0} := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite htwo m)
  let F (y : f.range) : {P : X E // (2^m : ℕ) • P=0} := ⟨y.val.toAdd,by
    obtain ⟨k,h⟩ := y.property
    rw [← h]; exact tors k⟩
  let : Finite f.range := Finite.of_injective F (fun a b h => Subtype.ext (congrArg (fun t : {P : X E // (2^m : ℕ) • P=0} => Multiplicative.ofAdd t.val) h))
  refine ⟨f,fun _ => rfl,inferInstance,?_⟩
  rw [Subgroup.index_ker]
  let embed (P : {P : X E // (2^n : ℕ) • P=0}) : f.range := ⟨Multiplicative.ofAdd P.val,by
    obtain ⟨k,hk,h⟩ := hit _ P.property
    exact ⟨⟨k,hk⟩,h⟩⟩
  exact Nat.card_le_card_of_injective embed (fun a b h => Subtype.ext (congrArg (fun t : f.range => t.val.toAdd) h))

/-- The subgroup fixing every geometric point killed by the specified power of two. -/
def torsionLevelKernel (E : Affine ℚ) (m : ℕ) : Subgroup G where
  carrier := {g | ∀ P : X E, (2^m : ℕ) • P=0 → (X E).ρ g P=P}
  one_mem' := by intro P _; rw [map_one]; rfl
  mul_mem' := by
    intro g h hg hh P hp
    rw [map_mul]; change (X E).ρ g ((X E).ρ h P)=P
    rw [hh _ hp,hg _ hp]
  inv_mem' := by
    intro g hg P hp
    have h := hg ((X E).ρ g⁻¹ P) (by rw [← map_nsmul,hp,map_zero])
    change (X E).ρ g ((X E).ρ g⁻¹ P)=(X E).ρ g⁻¹ P at h
    rw [← show (X E).ρ (g*g⁻¹) P=(X E).ρ g ((X E).ρ g⁻¹ P) from by rw [map_mul]; rfl,
      mul_inv_cancel,map_one] at h
    exact h.symm

theorem torsion_field_quotient (E : Affine ℚ) [E.IsElliptic]
    (c : G → X E) (n m : ℕ) (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (tors : ∀ g, (2^(m+1) : ℕ) • c g=0)
    (hit : ∀ P : X E, (2^n : ℕ) • P=0 → ∃ k : G,
      (∀ j (T : X E), (2^(j+1) : ℕ) • T=0 → (X E).ρ k T=T) ∧ c k=P) :
    ∃ f : torsionLevelKernel E (m+1) →* Multiplicative (X E),
      (∀ k, (f k).toAdd=c k) ∧ Finite f.range ∧
      Nat.card {P : X E // (2^n : ℕ) • P=0} ≤ f.ker.index := by
  apply finite_restriction_quotient E (torsionLevelKernel E (m+1)) c n (m+1) mul tors (fun _ hk => hk)
  intro P hp
  obtain ⟨k,hk,eq⟩ := hit P hp
  exact ⟨k,hk m,eq⟩

end DyadicDescent
#print axioms DyadicDescent.torsion_field_quotient

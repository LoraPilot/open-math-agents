import TwoDivisionField

/-! A single finite set of tests over the two-division field detects exactly
whether any given dyadic layer has stabilized. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

def FixesTwoTorsion (E : Affine ℚ) (g : G) := ∀ P : X E, (2 : ℕ) • P=0 → (X E).ρ g P=P

private theorem principal_mem (E : Affine ℚ) (Q : X E) :
    (fun g : G => (X E).ρ g Q-Q) ∈ selmerCocycles E := by
  obtain ⟨w,hw,hg⟩ := IsogenyFiber.subtract_principal E (0 : cocycles (X E) 1) (-Q)
  rw [map_zero] at hw
  apply (mem_selmerCocycles E _).mpr
  refine ⟨w,hw.symm ▸ E.tateShafarevich.zero_mem,?_⟩
  funext g
  rw [hg,map_neg]
  have h : DescentPrincipal.inhom (X E) 0 g=0 := by unfold DescentPrincipal.inhom; rw [map_zero]; rfl
  rw [h]; abel

/-- The test automorphisms can all be taken over Q(E[2]). -/
theorem exact_two_division_test (E : Affine ℚ) [E.IsElliptic] :
    ∃ W : Finset G, (∀ g ∈ W, FixesTwoTorsion E g) ∧
      ∀ n, TwoTest E W n ↔ NoGrowthAt E n := by
  classical
  let D := {c : selmerCocycles E // (2 : ℕ) • c=0}
  have : Finite D := Set.finite_coe_iff.mpr (finite_selmer_level E 1)
  let B := {c : D // ∃ g, FixesTwoTorsion E g ∧ c.val.val g ≠ 0}
  let := Fintype.ofFinite B
  let w (b : B) := b.property.choose
  let W := Finset.univ.image w
  refine ⟨W,?_,fun n => ⟨?_,two_test_of_no_growth E W n⟩⟩
  · intro g hg
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg
    exact b.property.choose_spec.1
  · intro pass
    obtain ⟨W₀,test⟩ := exact_two_test E
    apply (test n).mp
    intro c hc
    obtain ⟨Q,hQ,matchW⟩ := pass c hc
    let f : selmerCocycles E := (2^n : ℕ) • c - ⟨_,principal_mem E Q⟩
    have fval (g : G) : f.val g= (2^n : ℕ) • c.val g - ((X E).ρ g Q-Q) := rfl
    have tors (g : G) : (2 : ℕ) • f.val g=0 := by
      rw [fval,nsmul_sub,nsmul_sub,← map_nsmul,hQ,sub_self,sub_zero,← mul_smul,← pow_succ']
      exact congrArg (fun a : selmerCocycles E => a.val g) hc
    have vanish (g : G) (hg : FixesTwoTorsion E g) : f.val g=0 := by
      by_contra ne
      let b : B := ⟨⟨f,Subtype.ext (funext tors)⟩,g,hg,ne⟩
      apply b.property.choose_spec.2
      rw [show b.val.val.val (w b) = f.val (w b) from rfl,fval]
      exact sub_eq_zero.mpr (matchW _ (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩))
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp f.property
    obtain ⟨T,hT,hf⟩ := two_division_field_detects E f.val tors
      (fun g h => rep ▸ DescentPrincipal.inhom_mul z g h) vanish
    refine ⟨Q+T,fun g => ?_,fun g _ => ?_⟩
    · rw [nsmul_add,hT,add_zero,hQ]
    · have h := hf g
      rw [fval] at h
      rw [map_add]
      linear_combination (norm := abel) h

end DyadicDescent
#print axioms DyadicDescent.exact_two_division_test

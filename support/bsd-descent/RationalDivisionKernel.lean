import FiniteRestrictionQuotient

/-! Cutting out the rational Kummer contribution over a finite torsion field. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

/-- It suffices to fix one division point above each generator. Every principal
correction with rational multiple then vanishes on the resulting subgroup. -/
theorem fixes_all_rational_divisions (E : Affine ℚ) (m : ℕ) {ι : Type*}
    (Q : ι → X E) (g : G) (tors : g ∈ torsionLevelKernel E m)
    (lifts : ∀ j, (X E).ρ g (Q j)=Q j)
    (span : ∀ P : X E, (∀ h : G, (X E).ρ h P=P) →
      P ∈ AddSubgroup.closure (Set.range fun j => (2^m : ℕ) • Q j)) :
    ∀ A : X E, (∀ h : G, (X E).ρ h ((2^m : ℕ) • A)=(2^m : ℕ) • A) →
      (X E).ρ g A-A=0 := by
  let H := AddSubgroup.closure (Set.range Q)
  let times := nsmulAddMonoidHom (α := X E) (2^m)
  have covers : AddSubgroup.closure (Set.range fun j => (2^m : ℕ) • Q j) ≤ H.map times := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨Q j,AddSubgroup.subset_closure ⟨j,rfl⟩,rfl⟩
  have fixed : ∀ B ∈ H, (X E).ρ g B=B := by
    intro B hB
    induction hB using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact lifts j
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | neg x _ hx => rw [map_neg,hx]
  intro A hA
  obtain ⟨B,hB,eq⟩ := covers (span _ hA)
  have killed : (2^m : ℕ) • (A-B)=0 := by
    rw [nsmul_sub,sub_eq_zero]; exact eq.symm
  have h := tors (A-B) killed
  rw [map_sub,fixed B hB] at h
  exact sub_eq_zero.mpr (sub_left_inj.mp h)

end DyadicDescent
#print axioms DyadicDescent.fixes_all_rational_divisions

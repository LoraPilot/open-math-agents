import SelmerProjection
import SelmerRankCertificate

/-! The level-two Selmer group presented by locally trivial cocycles modulo
coboundaries of geometric two-torsion points. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

private noncomputable abbrev Z (E : Affine ℚ) :=
  (nsmulAddMonoidHom (α := selmerCocycles E) 2).ker

private def boundaries (E : Affine ℚ) : AddSubgroup (Z E) where
  carrier := {c | ∃ T : X E, 2 • T = 0 ∧ ∀ g, c.val.val g = (X E).ρ g T - T}
  zero_mem' := ⟨0,by simp,fun g => by simp⟩
  add_mem' := by
    rintro a b ⟨T,hT,ha⟩ ⟨U,hU,hb⟩
    refine ⟨T+U,by simp [smul_add,hT,hU],fun g => ?_⟩
    change a.val.val g + b.val.val g = _
    rw [ha,hb,map_add]; abel
  neg_mem' := by
    rintro a ⟨T,hT,ha⟩
    refine ⟨-T,by simp [smul_neg,hT],fun g => ?_⟩
    change -a.val.val g = _
    rw [ha,map_neg]; abel

noncomputable abbrev SelmerTwo (E : Affine ℚ) := Z E ⧸ boundaries E

noncomputable def selmerTwoToSha (E : Affine ℚ) : SelmerTwo E →+ E.tateShafarevich :=
  QuotientAddGroup.lift (boundaries E) ((cocycleProjection E).comp (Z E).subtype) (by
    rintro c ⟨T,_,eq⟩
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.val.property
    apply Subtype.ext
    exact (projection_spec E c.val z rep).trans
      (DescentPrincipal.π_eq_zero_of_inhom z T (fun g => (congrFun rep g).trans (eq g))))

theorem sha_layers_of_registered_selmer_count (E : Affine ℚ) [E.IsElliptic] (b : ℕ)
    (size : Nat.card (SelmerTwo E) ≤ b) (rational : Fin b ↪ SelmerTwo E)
    (zero : ∀ i, selmerTwoToSha E (rational i) = 0) (n : ℕ) :
    Nat.card (DyadicLayer E n) = 1 := by
  have : Finite (Z E) := Set.finite_coe_iff.mpr (by change {c : selmerCocycles E | 2 • c = 0}.Finite; simpa using finite_selmer_level E 1)
  have : Finite (SelmerTwo E) := Quotient.finite _
  apply sha_layers_of_selmer_count E b size rational (selmerTwoToSha E) zero _ n
  intro x hx
  obtain ⟨c,hc,rfl⟩ := projection_dyadic_surjective E 1 x (by simpa using hx)
  exact ⟨QuotientAddGroup.mk (⟨c,by simpa using hc⟩ : Z E),rfl⟩

end DyadicDescent
#print axioms DyadicDescent.sha_layers_of_registered_selmer_count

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

theorem exists_kummer_representative (E : Affine ℚ) (P : X E)
    (fixed : ∀ g, (X E).ρ g (2 • P) = 2 • P) :
    ∃ a : Z E, (∀ g, a.val.val g = (X E).ρ g P - P) ∧
      selmerTwoToSha E (QuotientAddGroup.mk a) = 0 := by
  obtain ⟨w,hw,hg⟩ := IsogenyFiber.subtract_principal E (0 : cocycles (X E) 1) (-P)
  rw [map_zero] at hw
  let c : selmerCocycles E := ⟨DescentPrincipal.inhom _ w,
    (mem_selmerCocycles E _).mpr ⟨w,hw.symm ▸ E.tateShafarevich.zero_mem,rfl⟩⟩
  have val (g) : c.val g = (X E).ρ g P - P := by
    change DescentPrincipal.inhom _ w g = _
    rw [hg,map_neg]
    have h0 : DescentPrincipal.inhom (X E) 0 g = 0 := by
      unfold DescentPrincipal.inhom; rw [map_zero]; rfl
    rw [h0]; abel
  have tors : 2 • c = 0 := by
    apply Subtype.ext; funext g
    change 2 • c.val g = 0
    rw [val,nsmul_sub,← map_nsmul,fixed,sub_self]
  exact ⟨⟨c,tors⟩,val,Subtype.ext ((projection_spec E c w rfl).trans hw)⟩

/-- Two Kummer representatives agree precisely when their doubled points
differ by twice a Galois-fixed point. -/
theorem kummer_classes_equal_iff (E : Affine ℚ) (a b : Z E) (P Q : X E)
    (ha : ∀ g, a.val.val g = (X E).ρ g P - P)
    (hb : ∀ g, b.val.val g = (X E).ρ g Q - Q) :
    (QuotientAddGroup.mk a : SelmerTwo E) = QuotientAddGroup.mk b ↔
      ∃ R : X E, (∀ g, (X E).ρ g R = R) ∧ 2 • R = 2 • (P-Q) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · rintro ⟨T,ht,h⟩
    refine ⟨P-Q-T,fun g => ?_,by rw [nsmul_sub,ht,sub_zero]⟩
    have eq := h g
    change a.val.val g - b.val.val g = _ at eq
    rw [ha,hb] at eq
    rw [map_sub,map_sub]
    rw [sub_eq_iff_eq_add.mp eq.symm]
    abel
  · rintro ⟨R,hr,hd⟩
    refine ⟨P-Q-R,by rw [nsmul_sub,hd,sub_self],fun g => ?_⟩
    change a.val.val g - b.val.val g = _
    rw [ha,hb,map_sub,map_sub,hr]
    abel

theorem sha_layers_of_distinct_rational_cosets (E : Affine ℚ) [E.IsElliptic] (b : ℕ)
    (size : Nat.card (SelmerTwo E) ≤ b) (P : Fin b → X E)
    (rat : ∀ i g, (X E).ρ g (P i) = P i)
    (distinct : ∀ i j, (∃ R : X E, (∀ g, (X E).ρ g R = R) ∧ 2 • R = P i - P j) → i = j)
    (n : ℕ) : Nat.card (DyadicLayer E n) = 1 := by
  choose Q half using fun i => geometric_half E (P i)
  have twice (i) : 2 • Q i = P i := by rw [two_nsmul,half]
  choose a val zero using fun i => exists_kummer_representative E (Q i) (by
    intro g; rw [twice,rat])
  apply sha_layers_of_registered_selmer_count E b size ⟨fun i => QuotientAddGroup.mk (a i),?_⟩ zero n
  intro i j eq
  apply distinct i j
  obtain ⟨R,hR,h⟩ := (kummer_classes_equal_iff E _ _ _ _ (val i) (val j)).mp eq
  exact ⟨R,hR,by simpa only [nsmul_sub,twice] using h⟩

theorem selmer_two_kernel_iff (E : Affine ℚ) (s : SelmerTwo E) :
    selmerTwoToSha E s = 0 ↔ ∃ (P : X E) (a : Z E),
      (∀ g, (X E).ρ g (2 • P) = 2 • P) ∧
      (∀ g, a.val.val g = (X E).ρ g P - P) ∧ QuotientAddGroup.mk a = s := by
  constructor
  · induction s using QuotientAddGroup.induction_on with
    | _ a =>
      intro zero
      obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp a.val.property
      have proj : cocycleProjection E a.val = 0 := zero
      have h := (projection_spec E a.val z rep).symm.trans (congrArg Subtype.val proj)
      obtain ⟨P,hP⟩ := DescentPrincipal.inhom_of_π_eq_zero z h
      have val (g) := (congrFun rep g).symm.trans (hP g)
      refine ⟨P,a,fun g => ?_,val,rfl⟩
      have tors := congrArg (fun d : selmerCocycles E => d.val g)
        (show 2 • a.val = 0 from a.property)
      change 2 • a.val.val g = 0 at tors
      rw [val,nsmul_sub,← map_nsmul] at tors
      exact sub_eq_zero.mp tors
  · rintro ⟨P,a,_,val,rfl⟩
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp a.val.property
    exact Subtype.ext ((projection_spec E a.val z rep).trans
      (DescentPrincipal.π_eq_zero_of_inhom z P (fun g => (congrFun rep g).trans (val g))))

end DyadicDescent
#print axioms DyadicDescent.sha_layers_of_registered_selmer_count
#print axioms DyadicDescent.kummer_classes_equal_iff
#print axioms DyadicDescent.sha_layers_of_distinct_rational_cosets
#print axioms DyadicDescent.selmer_two_kernel_iff

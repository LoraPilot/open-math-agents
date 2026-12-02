import SelmerProjection
import SelmerRankCertificate

/-! The level-two Selmer group presented by locally trivial cocycles modulo
coboundaries of geometric two-torsion points. -/

namespace DyadicDescent
variable {K : Type} [Field K] [NumberField K]
open WeierstrassCurve ContinuousCohomology
private noncomputable abbrev X (E : Affine K) := E.galoisRepresentation

private noncomputable abbrev ZAt (E : Affine K) (m : ℕ) :=
  (nsmulAddMonoidHom (α := selmerCocycles E) m).ker

private def boundariesAt (E : Affine K) (m : ℕ) : AddSubgroup (ZAt E m) where
  carrier := {c | ∃ T : X E, m • T = 0 ∧ ∀ g, c.val.val g = (X E).ρ g T - T}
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

noncomputable abbrev SelmerAt (E : Affine K) (m : ℕ) := ZAt E m ⧸ boundariesAt E m

noncomputable def selmerAtToSha (E : Affine K) (m : ℕ) : SelmerAt E m →+ E.tateShafarevich :=
  QuotientAddGroup.lift (boundariesAt E m) ((cocycleProjection E).comp (ZAt E m).subtype) (by
    rintro c ⟨T,_,eq⟩
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.val.property
    apply Subtype.ext
    exact (projection_spec E c.val z rep).trans
      (DescentPrincipal.π_eq_zero_of_inhom z T (fun g => (congrFun rep g).trans (eq g))))

private noncomputable abbrev Z (E : Affine K) := ZAt E 2
noncomputable abbrev SelmerTwo (E : Affine K) := SelmerAt E 2
noncomputable abbrev selmerTwoToSha (E : Affine K) := selmerAtToSha E 2

private noncomputable def doubleCocycle (E : Affine K) (m : ℕ) :
    ZAt E (m*2) →+ ZAt E m :=
  ((nsmulAddMonoidHom (α := selmerCocycles E) 2).comp (ZAt E (m*2)).subtype).codRestrict _
    (fun a => by change m • (2 • a.val) = 0; rw [← mul_smul]; exact a.property)

noncomputable def selmerDouble (E : Affine K) (m : ℕ) : SelmerAt E (m*2) →+ SelmerAt E m :=
  QuotientAddGroup.map _ _ (doubleCocycle E m) (by
    rintro c ⟨T,tors,eq⟩
    refine ⟨2 • T,by rw [← mul_smul,tors],fun g => ?_⟩
    change 2 • c.val.val g = _
    rw [eq,nsmul_sub,map_nsmul])

theorem selmer_double_to_sha (E : Affine K) (m : ℕ) (s : SelmerAt E (m*2)) :
    selmerAtToSha E m (selmerDouble E m s) = 2 • selmerAtToSha E (m*2) s := by
  induction s using QuotientAddGroup.induction_on with
  | _ c => exact map_nsmul (cocycleProjection E) 2 c.val

theorem selmer_dyadic_image (E : Affine K) [E.IsElliptic] (n : ℕ) (x : E.tateShafarevich) :
    (∃ s, selmerAtToSha E (2^n) s = x) ↔ (2^n : ℕ) • x = 0 := by
  constructor
  · rintro ⟨s,rfl⟩
    induction s using QuotientAddGroup.induction_on with
    | _ c =>
      change (2^n : ℕ) • cocycleProjection E c.val = 0
      rw [← map_nsmul,show (2^n : ℕ) • c.val = 0 from c.property,map_zero]
  · intro hx
    obtain ⟨c,hc,h⟩ := projection_dyadic_surjective E n x hx
    exact ⟨QuotientAddGroup.mk (⟨c,hc⟩ : ZAt E (2^n)),h⟩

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

theorem exists_kummer_representative_at (E : Affine K) (m : ℕ) (P : X E)
    (fixed : ∀ g, (X E).ρ g (m • P) = m • P) :
    ∃ a : ZAt E m, (∀ g, a.val.val g = (X E).ρ g P - P) ∧
      selmerAtToSha E m (QuotientAddGroup.mk a) = 0 := by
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
  have tors : m • c = 0 := by
    apply Subtype.ext; funext g
    change m • c.val g = 0
    rw [val,nsmul_sub,← map_nsmul,fixed,sub_self]
  exact ⟨⟨c,tors⟩,val,Subtype.ext ((projection_spec E c w rfl).trans hw)⟩

theorem exists_kummer_representative (E : Affine ℚ) (P : X E)
    (fixed : ∀ g, (X E).ρ g (2 • P) = 2 • P) :
    ∃ a : Z E, (∀ g, a.val.val g = (X E).ρ g P - P) ∧
      selmerTwoToSha E (QuotientAddGroup.mk a) = 0 :=
  exists_kummer_representative_at E 2 P fixed

/-- At level m, representatives agree when their multiples differ by m times a fixed point. -/
theorem kummer_classes_equal_at_iff (E : Affine K) (m : ℕ) (a b : ZAt E m) (P Q : X E)
    (ha : ∀ g, a.val.val g = (X E).ρ g P - P)
    (hb : ∀ g, b.val.val g = (X E).ρ g Q - Q) :
    (QuotientAddGroup.mk a : SelmerAt E m) = QuotientAddGroup.mk b ↔
      ∃ R : X E, (∀ g, (X E).ρ g R = R) ∧ m • R = m • (P-Q) := by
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

theorem kummer_classes_equal_iff (E : Affine ℚ) (a b : Z E) (P Q : X E)
    (ha : ∀ g, a.val.val g = (X E).ρ g P - P)
    (hb : ∀ g, b.val.val g = (X E).ρ g Q - Q) :
    (QuotientAddGroup.mk a : SelmerTwo E) = QuotientAddGroup.mk b ↔
      ∃ R : X E, (∀ g, (X E).ρ g R = R) ∧ 2 • R = 2 • (P-Q) :=
  kummer_classes_equal_at_iff E 2 a b P Q ha hb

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

theorem selmer_kernel_at_iff (E : Affine K) (m : ℕ) (s : SelmerAt E m) :
    selmerAtToSha E m s = 0 ↔ ∃ (P : X E) (a : ZAt E m),
      (∀ g, (X E).ρ g (m • P) = m • P) ∧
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
        (show m • a.val = 0 from a.property)
      change m • a.val.val g = 0 at tors
      rw [val,nsmul_sub,← map_nsmul] at tors
      exact sub_eq_zero.mp tors
  · rintro ⟨P,a,_,val,rfl⟩
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp a.val.property
    exact Subtype.ext ((projection_spec E a.val z rep).trans
      (DescentPrincipal.π_eq_zero_of_inhom z P (fun g => (congrFun rep g).trans (val g))))

theorem selmer_two_kernel_iff (E : Affine ℚ) (s : SelmerTwo E) :
    selmerTwoToSha E s = 0 ↔ ∃ (P : X E) (a : Z E),
      (∀ g, (X E).ρ g (2 • P) = 2 • P) ∧
      (∀ g, a.val.val g = (X E).ρ g P - P) ∧ QuotientAddGroup.mk a = s :=
  selmer_kernel_at_iff E 2 s

@[reducible] def selmerTowerOrder : ℕ → ℕ
  | 0 => 2
  | n+1 => selmerTowerOrder n * 2

theorem selmerTowerOrder_eq (n : ℕ) : selmerTowerOrder n = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selmerTowerOrder,ih,pow_succ (2 : ℕ) (n+1)]

theorem compatible_selmer_lift (E : Affine ℚ) [E.IsElliptic]
    (s : ℕ → E.tateShafarevich) (bot : 2 • s 0 = 0)
    (step : ∀ n, 2 • s (n+1) = s n) :
    ∃ a : (n : ℕ) → SelmerAt E (selmerTowerOrder n),
      (∀ n, selmerAtToSha E _ (a n) = s n) ∧
      ∀ n, selmerDouble E (selmerTowerOrder n) (a (n+1)) = a n := by
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s bot step
  let c (n : ℕ) : selmerCocycles E := ⟨DescentPrincipal.inhom _ (z n),
    (mem_selmerCocycles E _).mpr ⟨z n,(rep n).symm ▸ (s n).property,rfl⟩⟩
  let d (n : ℕ) : ZAt E (selmerTowerOrder n) := ⟨c n,by
    apply Subtype.ext; funext g
    change selmerTowerOrder n • DescentPrincipal.inhom _ (z n) g = 0
    rw [selmerTowerOrder_eq]; exact tors n g⟩
  refine ⟨fun n => QuotientAddGroup.mk (d n),fun n => ?_,fun n => ?_⟩
  · exact Subtype.ext ((projection_spec E (c n) (z n) rfl).trans (rep n))
  · apply congrArg ((QuotientAddGroup.mk : ZAt E (selmerTowerOrder n) → SelmerAt E (selmerTowerOrder n)))
    apply Subtype.ext; apply Subtype.ext; funext g; exact compat n g

private theorem kernel_tower (E : Affine K) [E.IsElliptic] (u : SelmerTwo E)
    (hu : selmerTwoToSha E u = 0) :
    ∃ a : (n : ℕ) → SelmerAt E (selmerTowerOrder n), a 0 = u ∧
      (∀ n, selmerAtToSha E _ (a n) = 0) ∧
      ∀ n, selmerDouble E _ (a (n+1)) = a n := by
  induction u using QuotientAddGroup.induction_on with
  | _ c =>
    let b : (cocycleProjection E).ker := ⟨c.val,hu⟩
    let q : ℕ → (cocycleProjection E).ker := Nat.rec b
      (fun _ v => (principal_kernel_two_divisible E v).choose)
    have step (n) : 2 • (q (n+1)).val = (q n).val :=
      congrArg Subtype.val (principal_kernel_two_divisible E (q n)).choose_spec
    have tors (n) : selmerTowerOrder n • (q n).val = 0 := by
      induction n with
      | zero => exact c.property
      | succ n ih => rw [selmerTowerOrder,mul_smul,step,ih]
    let d (n) : ZAt E (selmerTowerOrder n) := ⟨(q n).val,tors n⟩
    refine ⟨fun n => QuotientAddGroup.mk (d n),rfl,fun n => (q n).property,fun n => ?_⟩
    apply congrArg (QuotientAddGroup.mk : ZAt E (selmerTowerOrder n) → SelmerAt E _)
    exact Subtype.ext (step n)

theorem compatible_selmer_lift_with_base (E : Affine ℚ) [E.IsElliptic]
    (s : ℕ → E.tateShafarevich) (bot : 2 • s 0 = 0)
    (step : ∀ n, 2 • s (n+1) = s n)
    (u : SelmerTwo E) (hu : selmerTwoToSha E u = s 0) :
    ∃ a : (n : ℕ) → SelmerAt E (selmerTowerOrder n), a 0 = u ∧
      (∀ n, selmerAtToSha E _ (a n) = s n) ∧
      ∀ n, selmerDouble E _ (a (n+1)) = a n := by
  obtain ⟨a,proj,next⟩ := compatible_selmer_lift E s bot step
  let a0 : SelmerTwo E := a 0
  have h : selmerTwoToSha E (u-a0) = 0 := by
    rw [map_sub,hu,show selmerTwoToSha E a0 = s 0 from proj 0,sub_self]
  obtain ⟨k,base,zero,trans⟩ := kernel_tower E _ h
  refine ⟨fun n => k n + a n,by change (k 0 : SelmerTwo E) + a0 = u; rw [base,sub_add_cancel],fun n => ?_,fun n => ?_⟩
  · rw [map_add,zero,proj,zero_add]
  · exact (map_add (selmerDouble E (selmerTowerOrder n)) (k (n+1)) (a (n+1))).trans
      (congrArg₂ (· + ·) (trans n) (next n))

noncomputable def selmerToFirst (E : Affine K) :
    (n : ℕ) → SelmerAt E (selmerTowerOrder n) →+ SelmerTwo E
  | 0 => AddMonoidHom.id _
  | n+1 => (selmerToFirst E n).comp (selmerDouble E _)

private theorem first_to_sha (E : Affine K) (n : ℕ) (a : SelmerAt E (selmerTowerOrder n)) :
    selmerTwoToSha E (selmerToFirst E n a) = (2^n : ℕ) • selmerAtToSha E _ a := by
  induction n with
  | zero => simp [selmerToFirst]
  | succ n ih =>
    change selmerTwoToSha E (selmerToFirst E n (selmerDouble E _ a)) = _
    rw [ih,selmer_double_to_sha,pow_succ,mul_smul]

theorem selmer_finite_lift_iff (E : Affine K) [E.IsElliptic] (u : SelmerTwo E) (n : ℕ) :
    (∃ a, selmerToFirst E n a = u) ↔ ∃ x, (2^n : ℕ) • x = selmerTwoToSha E u := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_,(first_to_sha E n a).symm⟩
  · rintro ⟨x,hx⟩
    have two := (selmer_dyadic_image E 1 (selmerTwoToSha E u)).mp ⟨u,rfl⟩
    have killed : (2^(n+1) : ℕ) • x = 0 := by
      rw [pow_succ',mul_smul,hx]; simpa using two
    obtain ⟨v,hv⟩ := (selmer_dyadic_image E (n+1) x).mpr killed
    have lift : ∃ w : SelmerAt E (selmerTowerOrder n), selmerAtToSha E _ w = x := by
      rw [selmerTowerOrder_eq]; exact ⟨v,hv⟩
    obtain ⟨w,hw⟩ := lift
    have diff : selmerTwoToSha E (u - selmerToFirst E n w) = 0 := by
      rw [map_sub,first_to_sha,hw,hx,sub_self]
    obtain ⟨k,base,_,step⟩ := kernel_tower E _ diff
    have reduce (j : ℕ) : selmerToFirst E j (k j) = k 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        change selmerToFirst E j (selmerDouble E _ (k (j+1))) = _
        rw [step,ih]
    exact ⟨k n + w,by rw [map_add,reduce,base,sub_add_cancel]⟩

/-- Test a generating set of the surviving first-level classes. The point
witnesses may be chosen independently on the generators. -/
theorem no_growth_iff_kummer_generators (E : Affine ℚ) [E.IsElliptic] (n : ℕ)
    (S : Finset (SelmerTwo E)) (lifts : ∀ u ∈ S, u ∈ (selmerToFirst E n).range)
    (spans : (selmerToFirst E n).range ≤ AddSubgroup.closure (S : Set _) ⊔ (selmerTwoToSha E).ker) :
    NoGrowthAt E n ↔ ∀ u ∈ S, ∃ (P : X E) (a : Z E),
      (∀ g, (X E).ρ g (2 • P) = 2 • P) ∧
      (∀ g, a.val.val g = (X E).ρ g P-P) ∧ QuotientAddGroup.mk a = u := by
  simp_rw [← selmer_two_kernel_iff]
  constructor
  · intro stop u hu
    have mem := lifts u hu
    obtain ⟨x,hx⟩ := (selmer_finite_lift_iff E u n).mp mem
    have two := (selmer_dyadic_image E 1 _).mp ⟨u,rfl⟩
    have kill : (2^(n+1) : ℕ) • x = 0 := by rw [pow_succ',mul_smul,hx]; simpa using two
    exact hx.symm.trans (stop x kill)
  · intro test x kill
    have le : (selmerToFirst E n).range ≤ (selmerTwoToSha E).ker := by
      apply spans.trans (sup_le ?_ le_rfl)
      rw [AddSubgroup.closure_le]
      exact test
    have two : (2^1 : ℕ) • ((2^n : ℕ) • x) = 0 := by simpa only [pow_one,← mul_smul,← pow_succ'] using kill
    obtain ⟨u,hu⟩ := (selmer_dyadic_image E 1 _).mpr two
    exact hu ▸ le ((selmer_finite_lift_iff E u n).mpr ⟨x,hu.symm⟩)

/-- The first-level image reaches its intersection over all depths at a
finite level. This assertion alone does not put that image in the Kummer kernel. -/
theorem persistent_selmer_generators (E : Affine ℚ) [E.IsElliptic] :
    ∃ N : ℕ, ∃ S : Finset (SelmerTwo E),
      (∀ n ≥ N, (selmerToFirst E n).range = AddSubgroup.closure (S : Set _)) ∧
      (∀ u ∈ S, ∀ n, u ∈ (selmerToFirst E n).range) := by
  classical
  have : Finite (Z E) := Set.finite_coe_iff.mpr (by
    change {c : selmerCocycles E | 2 • c = 0}.Finite
    simpa using finite_selmer_level E 1)
  have : Finite (SelmerTwo E) := Quotient.finite _
  let R (n : ℕ) := (selmerToFirst E n).range
  have dec : Antitone R := by
    apply antitone_nat_of_succ_le
    rintro n u ⟨a,rfl⟩
    exact ⟨selmerDouble E _ a,rfl⟩
  let card (n : ℕ) := Nat.card (R n)
  have ex : ∃ k, ∃ n, card n = k := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec ex
  have stable (n : ℕ) (hn : N ≤ n) : R n = R N := by
    apply AddSubgroup.eq_of_le_of_card_ge (dec hn)
    change card N ≤ card n
    rw [hN]
    exact Nat.find_min' ex ⟨n,rfl⟩
  have fg : (R N).FG := (AddGroup.fg_iff_addSubgroup_fg _).mp inferInstance
  obtain ⟨S,gen⟩ := fg
  refine ⟨N,S,fun n hn => (stable n hn).trans gen.symm,?_⟩
  intro u hu n
  have base : u ∈ R N := gen ▸ AddSubgroup.subset_closure hu
  rcases le_total n N with le|le
  · exact dec le base
  · change u ∈ R n
    rw [stable n le]
    exact base

/-- It suffices to exclude each non-Kummer first-level class at its own
finite depth. There is no need to prescribe a common cutoff in advance. -/
theorem stabilization_iff_individual_selmer_cutoffs (E : Affine ℚ) [E.IsElliptic] :
    (∃ n, NoGrowthAt E n) ↔ ∀ u : SelmerTwo E, selmerTwoToSha E u ≠ 0 →
      ∃ n, u ∉ (selmerToFirst E n).range := by
  classical
  obtain ⟨N,S,stable,persistent⟩ := persistent_selmer_generators E
  constructor
  · rintro ⟨n,stop⟩ u nonzero
    refine ⟨n,fun mem => nonzero ?_⟩
    obtain ⟨x,hx⟩ := (selmer_finite_lift_iff E u n).mp mem
    have two := (selmer_dyadic_image E 1 _).mp ⟨u,rfl⟩
    have kill : (2^(n+1) : ℕ) • x = 0 := by rw [pow_succ',mul_smul,hx]; simpa using two
    exact hx.symm.trans (stop x kill)
  · intro cut
    refine ⟨N,(no_growth_iff_kummer_generators E N S (fun u hu => persistent u hu N)
      ((stable N le_rfl).le.trans le_sup_left)).mpr ?_⟩
    intro u hu
    apply (selmer_two_kernel_iff E u).mp
    by_contra h
    obtain ⟨n,absent⟩ := cut u h
    exact absent (persistent u hu n)

end DyadicDescent
#print axioms DyadicDescent.sha_layers_of_registered_selmer_count
#print axioms DyadicDescent.kummer_classes_equal_iff
#print axioms DyadicDescent.sha_layers_of_distinct_rational_cosets
#print axioms DyadicDescent.selmer_two_kernel_iff
#print axioms DyadicDescent.selmer_double_to_sha
#print axioms DyadicDescent.selmer_dyadic_image
#print axioms DyadicDescent.compatible_selmer_lift
#print axioms DyadicDescent.compatible_selmer_lift_with_base
#print axioms DyadicDescent.selmer_finite_lift_iff
#print axioms DyadicDescent.no_growth_iff_kummer_generators
#print axioms DyadicDescent.stabilization_iff_individual_selmer_cutoffs

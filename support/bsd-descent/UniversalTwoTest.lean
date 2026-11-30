import DyadicRepresentatives
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Rank

/-! An exact finite test, valid for every rational elliptic curve, for growth from
one dyadic layer to the next. Only the test domain at level two is fixed; the
input Selmer cocycles at higher depth still have to be determined. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

def TwoTest (E : Affine ℚ) (W : Finset G) (n : ℕ) : Prop :=
  ∀ c : selmerCocycles E, (2^(n+1) : ℕ) • c = 0 →
    ∃ Q : X E, (∀ g : G, (X E).ρ g (2 • Q) = 2 • Q) ∧
      ∀ g ∈ W, (2^n : ℕ) • c.val g = (X E).ρ g Q - Q

def NoGrowthAt (E : Affine ℚ) (n : ℕ) : Prop :=
  ∀ s : E.tateShafarevich, (2^(n+1) : ℕ) • s = 0 → (2^n : ℕ) • s = 0

private theorem closure_galois (K : Type) [Field K] [CharZero K] : IsGalois K (AlgebraicClosure K) := IsGalois.mk

/-- A common splitting quotient needs only one evaluation per generator. -/
theorem dyadic_detect_of_quotient (E : Affine ℚ) (n : ℕ) {F : Type*} [Group F] [Finite F]
    (f : G →* F) (onto : Function.Surjective f)
    (split : ∀ c : selmerCocycles E, (2^n : ℕ) • c = 0 → ∀ g ∈ f.ker, c.val g = 0) :
    ∃ W : Finset G, W.card ≤ Group.rank F ∧ ∀ c : selmerCocycles E, (2^n : ℕ) • c = 0 →
      (∀ g ∈ W, c.val g = 0) → ∀ g, c.val g = 0 := by
  classical
  obtain ⟨S,size,gen⟩ := Group.rank_spec F
  let lift := Function.surjInv onto
  have back := Function.rightInverse_surjInv onto
  refine ⟨S.image lift,Finset.card_image_le.trans size.le,fun c hc vanish => ?_⟩
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  have mul (g h : G) := DescentPrincipal.inhom_mul z g h
  simp only [rep] at mul
  have one : c.val 1 = 0 := by simpa using mul 1 1
  let H : Subgroup G :=
    { carrier := {g | c.val g = 0}
      one_mem' := one
      mul_mem' := fun {g h} hg hh => by
        change c.val g = 0 at hg
        change c.val h = 0 at hh
        simpa [hg,hh] using mul g h
      inv_mem' := fun {g} hg => by
        change c.val g = 0 at hg
        simpa [hg,one] using (mul g⁻¹ g).symm }
  have top : ⊤ ≤ H.map f := by
    rw [← gen,Subgroup.closure_le]
    intro y hy
    exact ⟨lift y,vanish _ (Finset.mem_image_of_mem _ hy),back y⟩
  have ker : f.ker ≤ H := split c hc
  intro g
  change g ∈ H
  rw [← Subgroup.comap_map_eq_self ker]
  exact top (Subgroup.mem_top (f g))

set_option backward.isDefEq.respectTransparency false in
theorem dyadic_detect (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    ∃ W : Finset G, ∀ c : selmerCocycles E, (2^n : ℕ) • c = 0 →
      (∀ g ∈ W, c.val g=0) → ∀ g, c.val g=0 := by
  classical
  obtain ⟨N,hN,normal,split⟩ := common_dyadic_splitting_field E n
  let : FiniteDimensional ℚ N := hN
  let galClosure : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois ℚ
  let finiteQuot : Finite (G ⧸ N.fixingSubgroup) := Nat.finite_of_card_ne_zero (by
    change N.fixingSubgroup.index ≠ 0
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne')
  let normalN : Normal ℚ N := normal
  let galN : IsGalois ℚ N := IsGalois.mk
  let normalFix : N.fixingSubgroup.Normal := by
    exact (InfiniteGalois.normal_iff_isGalois N).mpr galN
  let f := QuotientGroup.mk' N.fixingSubgroup
  obtain ⟨W,_,hW⟩ := dyadic_detect_of_quotient E n f (QuotientGroup.mk'_surjective _) (by
    intro c hc g hg
    exact split c hc g ((QuotientGroup.eq_one_iff g).mp hg))
  exact ⟨W,hW⟩

theorem two_test_of_no_growth (E : Affine ℚ) (W : Finset G) (n : ℕ) (noGrowth : NoGrowthAt E n) :
    TwoTest E W n := by
  intro c hc
  obtain ⟨z,hz,rep⟩ := (mem_selmerCocycles E _).mp c.property
  let s : E.tateShafarevich := ⟨π _ 1 z,hz⟩
  have annihilate (g : G) : (2^(n+1) : ℕ) • c.val g = 0 :=
    congrArg (fun a : selmerCocycles E => a.val g) hc
  have big : (2^(n+1) : ℕ) • s = 0 := by
    apply Subtype.ext
    change _ • (π _ 1 z) = 0
    rw [← map_nsmul]
    apply DescentPrincipal.π_eq_zero_of_inhom _ 0
    intro g; rw [inhom_multiple,rep,annihilate,map_zero,sub_zero]
  have small : π _ 1 ((2^n : ℕ) • z) = 0 := by
    rw [map_nsmul]; exact congrArg Subtype.val (noGrowth s big)
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ small
  have eq (g : G) : (2^n : ℕ) • c.val g = (X E).ρ g Q - Q := by
    simpa only [inhom_multiple,rep] using hQ g
  refine ⟨Q,fun g => ?_,fun g _ => eq g⟩
  apply sub_eq_zero.mp
  rw [map_nsmul,← nsmul_sub,← eq,← mul_smul,← pow_succ',annihilate]


theorem exact_two_test (E : Affine ℚ) [E.IsElliptic] :
    ∃ W : Finset G, ∀ n, TwoTest E W n ↔ NoGrowthAt E n := by
  obtain ⟨W,detect⟩ := dyadic_detect E 1
  simp only [pow_one] at detect
  refine ⟨W,fun n => ⟨?_,?_⟩⟩
  · intro test s hs
    obtain ⟨z,rep,hz⟩ := dyadic_representative E s (n+1) hs
    let c : selmerCocycles E := ⟨DescentPrincipal.inhom _ z,
      (mem_selmerCocycles E _).mpr ⟨z,rep.symm ▸ s.property,rfl⟩⟩
    have tors (g : G) : (2^(n+1) : ℕ) • c.val g = 0 := by
      change _ • DescentPrincipal.inhom _ z g = 0
      rw [← inhom_multiple,hz]; unfold DescentPrincipal.inhom; rw [map_zero]; rfl
    obtain ⟨Q,hQ,atW⟩ := test c (by apply Subtype.ext; funext g; exact tors g)
    let t := (2^n : ℕ) • z
    obtain ⟨w,hw,hg⟩ := IsogenyFiber.subtract_principal E t Q
    have mem : π _ 1 t ∈ E.tateShafarevich := by
      change π _ 1 ((2^n : ℕ) • z) ∈ _
      rw [map_nsmul,rep]; exact E.tateShafarevich.nsmul_mem s.property _
    let v : selmerCocycles E := ⟨DescentPrincipal.inhom _ w,
      (mem_selmerCocycles E _).mpr ⟨w,hw.symm ▸ mem,rfl⟩⟩
    have val (g : G) : v.val g = (2^n : ℕ) • c.val g - ((X E).ρ g Q - Q) := by
      exact (hg g).trans (congrArg (· - ((X E).ρ g Q - Q)) (inhom_multiple E z _ g))
    have vanish := detect v (by
      apply Subtype.ext; funext g
      change 2 • v.val g = 0
      rw [val,nsmul_sub,nsmul_sub,← map_nsmul,hQ,sub_self,sub_zero,← mul_smul,← pow_succ']
      exact tors g) (fun g h => by rw [val,atW g h,sub_self])
    have cl := DescentPrincipal.π_eq_zero_of_inhom w 0 (fun g => by
      rw [map_zero,sub_zero]; exact vanish g)
    apply Subtype.ext
    change (2^n : ℕ) • s.val = 0
    rw [← rep,← map_nsmul]
    exact hw.symm.trans cl
  · exact two_test_of_no_growth E W n

noncomputable def DyadicLayer (E : Affine ℚ) (n : ℕ) : AddSubgroup E.tateShafarevich :=
  (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).ker

private theorem layer_increasing (E : Affine ℚ) {i j : ℕ} (h : i≤j) :
    DyadicLayer E i ≤ DyadicLayer E j :=
  fun _ hx => OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.pow_smul_eq_zero_of_le h hx

theorem no_growth_persists (E : Affine ℚ) (n : ℕ) (h : NoGrowthAt E n)
    (i : ℕ) (hi : n ≤ i) : DyadicLayer E i = DyadicLayer E n := by
  apply le_antisymm _ (layer_increasing _ hi)
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    intro S hS
    have hd : (2 : ℕ) • S ∈ DyadicLayer E i := by
      change (2^i : ℕ) • (2 • S) = 0
      rw [← mul_smul,← pow_succ]; exact hS
    apply h
    rw [pow_succ (2 : ℕ) n,mul_smul]; exact ih hd

/-- Without any hypothesis on the torsion representation, the same finite list
works at every depth. A pass at n yields stabilization starting at n. -/
theorem stabilization_iff_eventual_two_test (E : Affine ℚ) [E.IsElliptic] :
    ∃ W : Finset G, ∀ N : ℕ, TwoTest E W N ↔
      ∀ n ≥ N, Nat.card (DyadicLayer E n) ≠ 0 ∧
        Nat.card (DyadicLayer E (n+1)) = Nat.card (DyadicLayer E n) := by
  obtain ⟨W,hW⟩ := exact_two_test E
  have fin (n : ℕ) : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite (Set.finite_coe_iff.mp (OMA.solution E)) n)
  refine ⟨W,fun N => (hW N).trans ⟨?_,?_⟩⟩
  · intro pass n hn
    rw [no_growth_persists E N pass n hn,no_growth_persists E N pass (n+1) (hn.trans n.le_succ)]
    let : Finite (DyadicLayer E N) := fin N
    exact ⟨Nat.card_pos.ne',rfl⟩
  · intro h
    let : Finite (DyadicLayer E (N+1)) := fin _
    have eq := AddSubgroup.eq_of_le_of_card_ge (layer_increasing E (Nat.le_succ N)) (h N le_rfl).2.le
    intro s hs
    change s ∈ DyadicLayer E N
    rw [eq]; exact hs

/-- One layer below the growth forced by a nonzero infinite dyadic tower
already certifies eventual stabilization. -/
theorem stabilization_iff_subtower_count (E : Affine ℚ) [E.IsElliptic] :
    (∃ N, ∀ n ≥ N, Nat.card (DyadicLayer E n) ≠ 0 ∧
      Nat.card (DyadicLayer E (n+1)) = Nat.card (DyadicLayer E n)) ↔
    ∃ n : ℕ, Nat.card (DyadicLayer E n) < 2^n := by
  let c (n : ℕ) := Nat.card (DyadicLayer E n)
  have fin (n : ℕ) : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
      (Set.finite_coe_iff.mp (OMA.solution E)) n)
  constructor
  · rintro ⟨N,h⟩
    have const (k : ℕ) : c (N+k) = c N := by
      induction k with
      | zero => rfl
      | succ k ih => exact ((h (N+k) (by omega)).2).trans ih
    refine ⟨N+c N,?_⟩
    change c (N+c N) < _
    rw [const]
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self)
  · rintro ⟨n,small⟩
    by_contra none
    have strict (k : ℕ) : c (k+1) ≠ c k := by
      intro he
      have : Finite (DyadicLayer E (k+1)) := fin _
      have eq := AddSubgroup.eq_of_le_of_card_ge (layer_increasing E k.le_succ) he.le
      have stop : NoGrowthAt E k := by
        intro x hx
        change x ∈ DyadicLayer E k
        rw [eq]; exact hx
      apply none
      refine ⟨k,fun m hm => ?_⟩
      rw [no_growth_persists E k stop m hm,no_growth_persists E k stop (m+1) (by omega)]
      exact ⟨Nat.card_pos.ne',rfl⟩
    have lower (k : ℕ) : 2^k ≤ c k := by
      induction k with
      | zero => exact Nat.card_pos
      | succ k ih =>
        obtain ⟨d,hd⟩ := AddSubgroup.card_dvd_of_le (layer_increasing E k.le_succ)
        change c (k+1) = c k * d at hd
        have pos : 0 < c (k+1) := Nat.card_pos
        have ne := strict k
        have two : 2 ≤ d := by
          by_contra! h
          interval_cases d <;> simp_all
        rw [pow_succ,hd]
        exact Nat.mul_le_mul ih two
    exact (Nat.not_lt_of_ge (lower n)) small

end DyadicDescent
#print axioms DyadicDescent.exact_two_test
#print axioms DyadicDescent.stabilization_iff_eventual_two_test
#print axioms DyadicDescent.stabilization_iff_subtower_count
#print axioms DyadicDescent.dyadic_detect_of_quotient

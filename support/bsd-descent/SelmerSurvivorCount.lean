import SelmerTwoQuotient

/-! Count the first-level Selmer classes lifting to a given dyadic level in
terms of successive registered Sha layers and the rational Kummer kernel. -/

namespace DyadicDescent
open WeierstrassCurve

noncomputable def layerToFirst (E : Affine ℚ) (n : ℕ) := (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).comp (DyadicLayer E (n+1)).subtype

private theorem layer_growth (E : Affine ℚ) (n : ℕ) :
    Nat.card (DyadicLayer E n) * Nat.card (layerToFirst E n).range =
      Nat.card (DyadicLayer E (n+1)) := by
  let f := layerToFirst E n
  let e : f.ker ≃ DyadicLayer E n :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        change (2^(n+1) : ℕ) • x.val = 0
        rw [pow_succ',mul_smul,show (2^n : ℕ) • x.val = 0 from x.property,smul_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cf := f.ker.card_mul_index
  rwa [AddSubgroup.index_ker,Nat.card_congr e] at cf

theorem selmer_survivor_count (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    Nat.card (selmerToFirst E n).range * Nat.card (DyadicLayer E n) =
      Nat.card (selmerTwoToSha E).ker * Nat.card (DyadicLayer E (n+1)) := by
  let f := layerToFirst E n
  let g := (selmerTwoToSha E).comp (selmerToFirst E n).range.subtype
  have same : f.range = g.range := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      have killed : 2 • f a = 0 := by
        change 2 • ((2^n : ℕ) • a.val) = 0
        rw [← mul_smul,← pow_succ']; exact a.property
      obtain ⟨u,hu⟩ := (selmer_dyadic_image E 1 (f a)).mpr (by simpa using killed)
      have mem := (selmer_finite_lift_iff E u n).mpr ⟨a.val,hu.symm⟩
      exact ⟨⟨u,mem⟩,hu⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨a,ha⟩ := (selmer_finite_lift_iff E u.val n).mp u.property
      have two := (selmer_dyadic_image E 1 (g u)).mp ⟨u.val,rfl⟩
      have killed : (2^(n+1) : ℕ) • a = 0 := by
        rw [pow_succ',mul_smul,ha]; simpa [g] using two
      exact ⟨⟨a,killed⟩,ha⟩
  let k : g.ker ≃ (selmerTwoToSha E).ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,(selmer_finite_lift_iff E x.val n).mpr
          ⟨0,(smul_zero _).trans (show selmerTwoToSha E x.val = 0 from x.property).symm⟩⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have cf := layer_growth E n
  have cg := g.ker.card_mul_index
  change Nat.card (DyadicLayer E n) * Nat.card f.range = _ at cf
  rw [same] at cf
  rw [AddSubgroup.index_ker,Nat.card_congr k] at cg
  rw [← cf,← cg]; ac_rfl

theorem eventual_sha_growth_factor (E : Affine ℚ) [E.IsElliptic] :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card (DyadicLayer E (n+1)) =
      Nat.card (DyadicLayer E n) * Nat.card (layerToFirst E N).range := by
  classical
  have finiteLayer (n : ℕ) : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
      (Set.finite_coe_iff.mp (OMA.solution E)) n)
  have dec : Antitone (fun n => (layerToFirst E n).range) := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨a,rfl⟩ := hx
    have h : 2 • a.val ∈ DyadicLayer E (n+1) := by
      change (2^(n+1) : ℕ) • (2 • a.val) = 0
      rw [← mul_smul,← pow_succ]; exact a.property
    exact ⟨⟨2 • a.val,h⟩, (mul_smul (2^n : ℕ) 2 a.val).symm⟩
  let c (n : ℕ) := Nat.card (layerToFirst E n).range
  have ex : ∃ k, ∃ n, c n = k := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec ex
  refine ⟨N,fun n hn => ?_⟩
  have : Finite (layerToFirst E N).range := Finite.of_surjective _ (layerToFirst E N).rangeRestrict_surjective
  have le : c n ≤ c N := Nat.card_le_card_of_injective
    (AddSubgroup.inclusion (dec hn)) (AddSubgroup.inclusion_injective _)
  have ge : c N ≤ c n := hN ▸ Nat.find_min' ex ⟨n,rfl⟩
  exact (layer_growth E n).symm.trans (congrArg (Nat.card (DyadicLayer E n) * ·) (le_antisymm le ge))

/-- A single finite cover of a dyadic Selmer group by fewer than 2^n cosets
of the Kummer kernel is equivalent to stabilization. -/
theorem stabilization_iff_selmer_coset_cover (E : Affine ℚ) [E.IsElliptic] :
    (∃ N, ∀ n ≥ N, Nat.card (DyadicLayer E n) ≠ 0 ∧
      Nat.card (DyadicLayer E (n+1)) = Nat.card (DyadicLayer E n)) ↔
    ∃ n : ℕ, ∃ reps : Finset (SelmerAt E (2^n)), reps.card < 2^n ∧
      ∀ a, ∃ b ∈ reps, a-b ∈ (selmerAtToSha E (2^n)).ker := by
  classical
  rw [stabilization_iff_subtower_count]
  have image (n : ℕ) : (selmerAtToSha E (2^n)).range = DyadicLayer E n := by
    ext x
    exact selmer_dyadic_image E n x
  have size (n : ℕ) : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
      (Set.finite_coe_iff.mp (OMA.solution E)) n)
  constructor
  · rintro ⟨n,small⟩
    let f := selmerAtToSha E (2^n)
    letI : Finite f.range := by change Finite (selmerAtToSha E (2^n)).range; rw [image]; exact size n
    letI := Fintype.ofFinite f.range
    let lift := Function.surjInv f.rangeRestrict_surjective
    have back := Function.rightInverse_surjInv f.rangeRestrict_surjective
    refine ⟨n,Finset.univ.image lift,lt_of_le_of_lt Finset.card_image_le ?_,?_⟩
    · rw [Finset.card_univ,← Nat.card_eq_fintype_card]
      change Nat.card (selmerAtToSha E (2^n)).range < _
      rwa [image]
    · intro a
      refine ⟨lift (f.rangeRestrict a),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      exact (map_sub f _ _).trans (sub_eq_zero.mpr (congrArg Subtype.val (back (f.rangeRestrict a))).symm)
  · rintro ⟨n,reps,small,covers⟩
    let f := selmerAtToSha E (2^n)
    have onto : Function.Surjective (fun b : reps => f.rangeRestrict b.val) := by
      rintro ⟨_,a,rfl⟩
      obtain ⟨b,hb,eq⟩ := covers a
      refine ⟨⟨b,hb⟩,Subtype.ext ?_⟩
      change f (a-b) = 0 at eq
      exact (sub_eq_zero.mp ((map_sub f a b).symm.trans eq)).symm
    refine ⟨n,?_⟩
    rw [← image n]
    exact lt_of_le_of_lt (Nat.card_le_card_of_surjective _ onto) (by simpa using small)

/-- At a specified depth, any finite descent invariant separating distinct Sha
images bounds the exponent. Only the values attained by Selmer classes count. -/
theorem stabilization_depth_of_finite_signatures (E : Affine ℚ) [E.IsElliptic] (n : ℕ)
    {D : Type*} (signature : SelmerAt E (2^(n+1)) → D) [Finite (Set.range signature)]
    (separates : ∀ a b, signature a = signature b → a-b ∈ (selmerAtToSha E (2^(n+1))).ker)
    (small : Nat.card (Set.range signature) < 2^(n+1)) :
    ∀ m ≥ n, Nat.card (DyadicLayer E m) ≠ 0 ∧
      Nat.card (DyadicLayer E (m+1)) = Nat.card (DyadicLayer E m) := by
  classical
  let L := DyadicLayer E (n+1)
  let lift (x : L) := ((selmer_dyadic_image E (n+1) x.val).mpr x.property).choose
  have spec (x : L) : selmerAtToSha E _ (lift x) = x.val :=
    ((selmer_dyadic_image E (n+1) x.val).mpr x.property).choose_spec
  let f (x : L) : Set.range signature := ⟨signature (lift x),lift x,rfl⟩
  have inj : Function.Injective f := by
    intro x y h
    have e := separates _ _ (congrArg Subtype.val h)
    change selmerAtToSha E _ (lift x-lift y) = 0 at e
    rwa [map_sub,spec,spec,sub_eq_zero,Subtype.val_inj] at e
  have : Finite L := Finite.of_injective f inj
  have bound := lt_of_le_of_lt (Nat.card_le_card_of_injective f inj) small
  have stop : NoGrowthAt E n := by
    intro s hs
    let x : L := ⟨s,hs⟩
    by_contra h
    have ord : addOrderOf x = 2^(n+1) := by
      apply addOrderOf_eq_prime_pow
      · intro hz; exact h (congrArg Subtype.val hz)
      · exact Subtype.ext hs
    exact (Nat.not_lt_of_ge (addOrderOf_le_card (x := x))) (bound.trans_eq ord.symm)
  intro m hm
  rw [no_growth_persists E n stop m hm,no_growth_persists E n stop (m+1) (by omega)]
  have : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite
      (Set.finite_coe_iff.mp (OMA.solution E)) n)
  exact ⟨Nat.card_pos.ne',rfl⟩

/-- The same finite list tests equality of all Sha images at the given depth,
allowing principal corrections from division points of rational points. -/
theorem finite_principal_equivalence (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    ∃ W : Finset (Field.absoluteGaloisGroup ℚ), ∀ a b : selmerCocycles E,
      (2^n : ℕ) • a = 0 → (2^n : ℕ) • b = 0 →
      (cocycleProjection E a = cocycleProjection E b ↔
        ∃ Q : E.galoisRepresentation,
          (∀ g, E.galoisRepresentation.ρ g ((2^n : ℕ) • Q) = (2^n : ℕ) • Q) ∧
          ∀ g ∈ W, a.val g - b.val g = E.galoisRepresentation.ρ g Q - Q) := by
  obtain ⟨W,detect⟩ := dyadic_detect E n
  refine ⟨W,fun a b ha hb => ?_⟩
  obtain ⟨z,hz,rep⟩ := (mem_selmerCocycles E _).mp (a-b).property
  have kill : (2^n : ℕ) • (a-b) = 0 := by rw [nsmul_sub,ha,hb,sub_self]
  have spec := projection_spec E (a-b) z rep
  rw [map_sub] at spec
  constructor
  · intro h
    rw [h,sub_self] at spec
    obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero z spec.symm
    rw [rep] at hQ
    refine ⟨Q,fun g => sub_eq_zero.mp ?_,fun g _ => hQ g⟩
    rw [map_nsmul,← nsmul_sub,← hQ]
    exact congrArg (fun c : selmerCocycles E => c.val g) kill
  · rintro ⟨Q,fix,matchW⟩
    obtain ⟨w,hw,eval⟩ := IsogenyFiber.subtract_principal E z Q
    let v : selmerCocycles E := ⟨_,(mem_selmerCocycles E _).mpr ⟨w,hw.symm ▸ hz,rfl⟩⟩
    have val (g) : v.val g = (a-b).val g - (E.galoisRepresentation.ρ g Q-Q) := by
      change DescentPrincipal.inhom _ w g = _
      rw [eval,rep]
    have zero := detect v (by
      apply Subtype.ext; funext g
      change (2^n : ℕ) • v.val g = 0
      rw [val,nsmul_sub,nsmul_sub,← map_nsmul,fix,sub_self,sub_zero]
      exact congrArg (fun c : selmerCocycles E => c.val g) kill)
      (fun g hg => by rw [val]; exact sub_eq_zero.mpr (matchW g hg))
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact spec.trans (hw.symm.trans (DescentPrincipal.π_eq_zero_of_inhom w 0
      (fun g => by rw [map_zero,sub_zero]; exact zero g)))

/-- Each class may use a different splitting subgroup. Its index need only
avoid the full two-power at the tested level. -/
theorem no_growth_of_splitting_indices (E : Affine ℚ) [E.IsElliptic] (n : ℕ)
    (split : ∀ c : selmerCocycles E, (2^(n+1) : ℕ) • c = 0 →
      ∃ H : Subgroup (Field.absoluteGaloisGroup ℚ), Finite (Field.absoluteGaloisGroup ℚ ⧸ H) ∧
        ¬ 2^(n+1) ∣ H.index ∧
          ∃ Q : E.galoisRepresentation, ∀ g ∈ H, c.val g = E.galoisRepresentation.ρ g Q-Q) :
    NoGrowthAt E n := by
  intro s hs
  obtain ⟨c,hc,proj⟩ := projection_dyadic_surjective E (n+1) s hs
  obtain ⟨H,fin,degree,Q,hQ⟩ := split c hc
  have killed := index_kills_principal_restriction E c H Q hQ
  rw [proj] at killed
  by_contra h
  have order : addOrderOf s = 2^(n+1) := addOrderOf_eq_prime_pow h hs
  exact degree (order ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr killed)

open scoped Classical in
/-- A common upper bound on the degrees of the individual correction fields
can be compared with the smallest point-field degree at a single torsion order. -/
theorem no_growth_of_point_field_degrees (E : Affine ℚ) [E.IsElliptic] (k B : ℕ)
    (large : ∀ x y (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      addOrderOf (Affine.Point.some x y h) = 2^(k+1) →
      B < Module.finrank ℚ (IntermediateField.adjoin ℚ {x,y}))
    (correct : ∀ c : selmerCocycles E, (2^(k+1) : ℕ) • c = 0 →
      ∃ H : Subgroup (Field.absoluteGaloisGroup ℚ), ∃ _ : H.Normal,
        let d := Module.finrank ℚ (IntermediateField.fixedField H)
        0 < d ∧ d ≤ B ∧ ∃ V : E.galoisRepresentation,
          (∀ g ∈ H, c.val g = E.galoisRepresentation.ρ g V-V) ∧
          ∀ g, E.galoisRepresentation.ρ g ((2^(k+1) : ℕ) • V) = (2^(k+1) : ℕ) • V) :
    NoGrowthAt E k := by
  intro s hs
  obtain ⟨c,hc,proj⟩ := projection_dyadic_surjective E (k+1) s hs
  obtain ⟨H,normal,pos,bound,V,ker,rational⟩ := correct c hc
  rw [← proj]
  apply sha_bound_of_point_field_degree E c (k+1) k hc (QuotientGroup.mk' H) V
  · simpa only [QuotientGroup.ker_mk'] using ker
  · exact rational
  · rw [QuotientGroup.ker_mk']
    intro x y h order dvd
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos dvd)) (bound.trans_lt (large x y h order))

/-- At the bottom of a dyadic lift, an odd twisted orbit detects precisely
the vanishing needed for stabilization. A global correction gives orbit size one. -/
theorem no_growth_iff_odd_twisted_orbit (E : Affine ℚ) [E.IsElliptic] (n : ℕ) :
    NoGrowthAt E n ↔ ∀ c : selmerCocycles E, (2^(n+1) : ℕ) • c = 0 →
      ∃ V : E.galoisRepresentation, ¬ 2 ∣ (Set.range (fun g =>
        E.galoisRepresentation.ρ g V - (2^n : ℕ) • c.val g)).ncard := by
  classical
  constructor
  · intro stop c hc
    let b := (2^n : ℕ) • c
    have killed : (2^(n+1) : ℕ) • cocycleProjection E c = 0 := by rw [← map_nsmul,hc,map_zero]
    have trivial : cocycleProjection E b = 0 := (map_nsmul _ _ _).trans (stop _ killed)
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp b.property
    have hz := projection_spec E b z rep
    rw [trivial] at hz
    obtain ⟨V,eq⟩ := DescentPrincipal.inhom_of_π_eq_zero z hz.symm
    rw [rep] at eq
    refine ⟨V,?_⟩
    have single (g) : E.galoisRepresentation.ρ g V - (2^n : ℕ) • c.val g = V := by
      change _ - b.val g = V
      rw [eq]; abel
    simp [single]
  · intro test s hs
    obtain ⟨c,hc,proj⟩ := projection_dyadic_surjective E (n+1) s hs
    obtain ⟨V,odd⟩ := test c hc
    let b := (2^n : ℕ) • c
    have ann := (twisted_orbit_annihilates E b V).2
    have hb : cocycleProjection E b = (2^n : ℕ) • s := (map_nsmul _ _ _).trans (congrArg _ proj)
    rw [hb] at ann
    by_contra ne
    have order : addOrderOf ((2^n : ℕ) • s) = 2^((0 : ℕ)+1) := by
      apply addOrderOf_eq_prime_pow
      · simpa using ne
      · simpa only [zero_add,pow_one,← mul_smul,← pow_succ'] using hs
    have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ann
    rw [order] at dvd
    apply odd
    exact dvd

end DyadicDescent
#print axioms DyadicDescent.selmer_survivor_count
#print axioms DyadicDescent.eventual_sha_growth_factor
#print axioms DyadicDescent.stabilization_iff_selmer_coset_cover
#print axioms DyadicDescent.stabilization_depth_of_finite_signatures
#print axioms DyadicDescent.finite_principal_equivalence
#print axioms DyadicDescent.no_growth_of_splitting_indices
#print axioms DyadicDescent.no_growth_of_point_field_degrees
#print axioms DyadicDescent.no_growth_iff_odd_twisted_orbit

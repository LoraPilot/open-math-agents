import DyadicRepresentatives
import Mathlib.GroupTheory.Sylow
import Mathlib.FieldTheory.Galois.Profinite

/-! Project native locally trivial cocycles onto registered Sha. The principal
kernel is divisible by two, including on each successive torsion layer. -/

namespace DyadicDescent
variable {K : Type} [Field K] [NumberField K]
open ContinuousCohomology WeierstrassCurve
open scoped Classical
private noncomputable abbrev X (E : Affine K) := E.galoisRepresentation

private theorem inhom_injective (E : Affine K) : Function.Injective (DescentPrincipal.inhom (X E)) := by
  intro z w h
  apply DescentPrincipal.iCycles_injective
  apply Subtype.ext
  ext g k
  rw [DescentPrincipal.cochain_eq,DescentPrincipal.cochain_eq,h]

noncomputable def cocycleProjection (E : Affine K) : selmerCocycles E →+ E.tateShafarevich := by
  let z (c : selmerCocycles E) := ((mem_selmerCocycles E _).mp c.property).choose
  have rep (c : selmerCocycles E) := ((mem_selmerCocycles E _).mp c.property).choose_spec
  refine { toFun := fun c => ⟨π _ 1 (z c),(rep c).1⟩
           map_zero' := ?_
           map_add' := ?_ }
  · apply Subtype.ext; change π _ 1 (z 0) = 0
    have eq : z 0 = 0 := by
      apply inhom_injective
      rw [(rep 0).2]; funext g
      unfold DescentPrincipal.inhom; rw [map_zero]; rfl
    rw [eq,map_zero]
  · intro a b
    apply Subtype.ext
    change π _ 1 (z (a+b)) = π _ 1 (z a) + π _ 1 (z b)
    rw [← map_add]
    apply congrArg; apply inhom_injective
    rw [(rep (a+b)).2]
    funext g
    change a.val g + b.val g = _
    rw [← (rep a).2,← (rep b).2]
    unfold DescentPrincipal.inhom; rw [map_add]; rfl

theorem projection_spec (E : Affine K) (c : selmerCocycles E) (z : cocycles (X E) 1)
    (h : DescentPrincipal.inhom _ z = c.val) : (cocycleProjection E c).val = π _ 1 z := by
  let ex := (mem_selmerCocycles E c.val).mp c.property
  exact congrArg (π (X E) 1).hom (inhom_injective E (ex.choose_spec.2.trans h.symm))

theorem projection_dyadic_surjective (E : Affine K) [E.IsElliptic] (m : ℕ)
    (s : E.tateShafarevich) (hs : (2^m : ℕ) • s = 0) :
    ∃ c : selmerCocycles E, (2^m : ℕ) • c = 0 ∧ cocycleProjection E c = s := by
  obtain ⟨z,rep,tors⟩ := dyadic_representative E s m hs
  let c : selmerCocycles E := ⟨DescentPrincipal.inhom _ z,
    (mem_selmerCocycles E _).mpr ⟨z,rep.symm ▸ s.property,rfl⟩⟩
  refine ⟨c,?_,Subtype.ext ((projection_spec E c z rfl).trans rep)⟩
  apply Subtype.ext; funext g
  change (2^m : ℕ) • DescentPrincipal.inhom _ z g = 0
  rw [← inhom_multiple,tors]; unfold DescentPrincipal.inhom; rw [map_zero]; rfl

theorem principal_kernel_two_divisible (E : Affine ℚ) [E.IsElliptic] (a : (cocycleProjection E).ker) :
    ∃ b : (cocycleProjection E).ker, (2 : ℕ) • b = a := by
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp a.val.property
  have zero := (projection_spec E _ z rep).symm.trans
    (congrArg (fun s : E.tateShafarevich => s.val) (show cocycleProjection E a.val=0 from a.property))
  obtain ⟨P,hP⟩ := DescentPrincipal.inhom_of_π_eq_zero z zero
  obtain ⟨Q,hQ⟩ := geometric_half E P
  obtain ⟨w,hw,hg⟩ := IsogenyFiber.subtract_principal E (0 : cocycles (X E) 1) (-Q)
  rw [map_zero] at hw
  let d : selmerCocycles E := ⟨DescentPrincipal.inhom _ w,
    (mem_selmerCocycles E _).mpr ⟨w,hw.symm ▸ E.tateShafarevich.zero_mem,rfl⟩⟩
  refine ⟨⟨d,Subtype.ext ((projection_spec E d w rfl).trans hw)⟩,?_⟩
  apply Subtype.ext; apply Subtype.ext; funext g
  change 2 • DescentPrincipal.inhom _ w g = a.val.val g
  rw [hg,← rep,hP,← hQ,map_add,map_neg,two_nsmul]
  have h0 : DescentPrincipal.inhom (X E) 0 g = 0 := by unfold DescentPrincipal.inhom; rw [map_zero]; rfl
  rw [h0]
  abel

/-- A finite-index subgroup on which a cocycle is principal gives an
annihilator of its registered Sha class, even for a nonnormal subgroup. -/
theorem index_kills_principal_restriction (E : Affine ℚ)
    (c : selmerCocycles E) (H : Subgroup (Field.absoluteGaloisGroup ℚ))
    [Finite (Field.absoluteGaloisGroup ℚ ⧸ H)] (Q : X E)
    (principal : ∀ g ∈ H, c.val g = (X E).ρ g Q - Q) :
    H.index • cocycleProjection E c = 0 := by
  classical
  let G := Field.absoluteGaloisGroup ℚ
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  obtain ⟨w,hw,eval⟩ := IsogenyFiber.subtract_principal E z Q
  let d := DescentPrincipal.inhom (X E) w
  have zero (g : G) (h : g ∈ H) : d g = 0 := by
    change DescentPrincipal.inhom _ w g = 0
    rw [eval,rep,principal g h,sub_self]
  let u (q : G ⧸ H) := d q.out
  have key (g : G) : u (QuotientGroup.mk g) = d g := by
    obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul H g
    change d _ = d g
    rw [hk]
    exact (DescentPrincipal.inhom_mul w g k.val).trans (by rw [show DescentPrincipal.inhom _ w k.val = 0 from zero _ k.property,map_zero,add_zero])
  have act (g : G) (q : G ⧸ H) : u (g • q) = d g + (X E).ρ g (u q) := by
    induction q using QuotientGroup.induction_on with
    | _ h =>
      change u (QuotientGroup.mk (g*h)) = d g + (X E).ρ g (u (QuotientGroup.mk h))
      rw [key,key]; exact DescentPrincipal.inhom_mul w g h
  have sum (g : G) := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) u
  apply Subtype.ext
  change H.index • (cocycleProjection E c).val = 0
  rw [projection_spec E c z rep,← hw,← map_nsmul]
  apply DescentPrincipal.π_eq_zero_of_inhom _ (-(∑ q, u q))
  intro g
  rw [inhom_multiple,map_neg]
  change H.index • d g = _
  have eq := sum g
  change ∑ q, u (g • q) = ∑ q, u q at eq
  simp only [act,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at eq
  rw [show H.index = Fintype.card (G ⧸ H) from Nat.card_eq_fintype_card]
  rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  exact eq_sub_of_add_eq eq

/-- A dyadic class vanishes exactly when its cocycle is principal on the
preimage of a Sylow two-subgroup in any finite Galois quotient. -/
theorem sylow_restriction_detects (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (P : Sylow 2 F) :
    cocycleProjection E c = 0 ↔ ∃ Q : X E,
      ∀ g, f g ∈ P → c.val g = (X E).ρ g Q-Q := by
  constructor
  · intro h
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
    have hz := projection_spec E c z rep
    rw [h] at hz
    obtain ⟨Q,eq⟩ := DescentPrincipal.inhom_of_π_eq_zero z hz.symm
    exact ⟨Q,fun g _ => (congrFun rep g).symm.trans (eq g)⟩
  · rintro ⟨Q,eq⟩
    let H := P.toSubgroup.comap f
    have idx : H.index = P.toSubgroup.index := P.toSubgroup.index_comap_of_surjective onto
    have odd : ¬ 2 ∣ H.index := idx ▸ P.not_dvd_index
    have : Finite (Field.absoluteGaloisGroup ℚ ⧸ H) := Nat.finite_of_card_ne_zero
      (fun h => odd (by change H.index = 0 at h; rw [h]; exact dvd_zero 2))
    have k := index_kills_principal_restriction E c H Q eq
    have d := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr k)
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
    rw [(Nat.prime_two.coprime_pow_of_not_dvd odd).gcd_eq_one] at d
    simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp d)

/-- A correction on a subgroup covering the Sylow group suffices if it
also matches the cocycle on the kernel of the quotient. -/
theorem sylow_lift_correction (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (P : Sylow 2 F) (D : Subgroup (Field.absoluteGaloisGroup ℚ))
    (covers : P.toSubgroup ≤ D.map f) (Q : X E)
    (localEq : ∀ g ∈ D, c.val g = (X E).ρ g Q-Q)
    (kernelEq : ∀ g ∈ f.ker, c.val g = (X E).ρ g Q-Q) : cocycleProjection E c = 0 := by
  apply (sylow_restriction_detects E c n tors f onto P).mpr
  refine ⟨Q,fun g hg => ?_⟩
  obtain ⟨d,hd,same⟩ := covers hg
  have hk : d⁻¹*g ∈ f.ker := by change f (d⁻¹*g) = 1; simp [same]
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  have eq := DescentPrincipal.inhom_mul z d (d⁻¹*g)
  rw [rep,mul_inv_cancel_left,localEq d hd,kernelEq _ hk,map_sub] at eq
  have act : (X E).ρ d ((X E).ρ (d⁻¹*g) Q) = (X E).ρ g Q := by
    change ((X E).ρ d * (X E).ρ (d⁻¹*g)) Q = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [act] at eq
  exact eq.trans (by abel)

/-- A multiple vanishes precisely when the two restriction corrections can
be reconciled by adding points fixed by their respective subgroups. -/
theorem sylow_correction_annihilator (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (P : Sylow 2 F) (D : Subgroup (Field.absoluteGaloisGroup ℚ))
    (covers : P.toSubgroup ≤ D.map f) (U V : X E)
    (loc : ∀ g ∈ D, c.val g = (X E).ρ g U-U)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V) (m : ℕ) :
    m • cocycleProjection E c = 0 ↔ ∃ A B : X E,
      (∀ g ∈ D, (X E).ρ g A = A) ∧ (∀ g ∈ f.ker, (X E).ρ g B = B) ∧
      m • (U-V) = A+B := by
  let b := m • c
  have proj : cocycleProjection E b = m • cocycleProjection E c := map_nsmul _ _ _
  have scaled (g) (Z : X E) (h : c.val g = (X E).ρ g Z-Z) :
      b.val g = (X E).ρ g (m • Z)-m • Z := by
    change m • c.val g = _
    rw [h,nsmul_sub,map_nsmul]
  rw [← proj,nsmul_sub]
  constructor
  · intro trivial
    obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp b.property
    have hz := projection_spec E b z rep
    rw [trivial] at hz
    obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero z hz.symm
    rw [rep] at hQ
    refine ⟨m • U-Q,Q-m • V,fun g hg => ?_,fun g hg => ?_,by abel⟩
    · rw [map_sub]
      have h := (scaled g U (loc g hg)).symm.trans (hQ g)
      rw [sub_eq_iff_eq_add.mp h]; abel
    · rw [map_sub]
      have h := (hQ g).symm.trans (scaled g V (ker g hg))
      rw [sub_eq_iff_eq_add.mp h]; abel
  · rintro ⟨A,B,hA,hB,sum⟩
    have eq : m • U-A = m • V+B := by rw [sub_eq_iff_eq_add.mp sum]; abel
    apply sylow_lift_correction E b n (by rw [proj,smul_comm,tors,smul_zero]) f onto P D covers (m • U-A)
    · intro g hg
      rw [scaled g U (loc g hg),map_sub,hA g hg]; abel
    · intro g hg
      rw [eq,scaled g V (ker g hg),map_add,hB g hg]; abel

/-- Transfer from the subgroup where the correction difference is fixed.
Only its image in the finite quotient enters the annihilator. -/
theorem correction_stabilizer_index (E : Affine ℚ) (c : selmerCocycles E)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (L : Subgroup (Field.absoluteGaloisGroup ℚ))
    (U V : X E) (loc : ∀ g ∈ L, c.val g = (X E).ρ g U-U)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V)
    (fixed : ∀ g ∈ L, (X E).ρ g (U-V) = U-V) :
    (L.map f).index • cocycleProjection E c = 0 := by
  let H := (L.map f).comap f
  have idx : H.index = (L.map f).index := (L.map f).index_comap_of_surjective onto
  have : Finite (Field.absoluteGaloisGroup ℚ ⧸ H) := Nat.finite_of_card_ne_zero (by
    change H.index ≠ 0
    rw [idx]; exact Subgroup.index_ne_zero_of_finite)
  rw [← idx]
  apply index_kills_principal_restriction E c H V
  intro g hg
  obtain ⟨d,hd,same⟩ := hg
  have hk : d⁻¹*g ∈ f.ker := by change f (d⁻¹*g) = 1; simp [same]
  have fix := fixed d hd
  rw [map_sub] at fix
  have matchD : c.val d = (X E).ρ d V-V := by
    rw [loc d hd,sub_eq_iff_eq_add.mp fix]; abel
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  have eq := DescentPrincipal.inhom_mul z d (d⁻¹*g)
  rw [rep,mul_inv_cancel_left,matchD,ker _ hk,map_sub] at eq
  have act : (X E).ρ d ((X E).ρ (d⁻¹*g) V) = (X E).ρ g V := by
    change ((X E).ρ d * (X E).ρ (d⁻¹*g)) V = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [act] at eq
  exact eq.trans (by abel)

theorem correction_relative_index (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (P : Sylow 2 F) (D L : Subgroup (Field.absoluteGaloisGroup ℚ))
    (leD : L ≤ D) (covers : P.toSubgroup ≤ D.map f) (U V : X E)
    (loc : ∀ g ∈ D, c.val g = (X E).ρ g U-U)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V)
    (fixed : ∀ g ∈ L, (X E).ρ g (U-V) = U-V) :
    (L.map f).relIndex (D.map f) • cocycleProjection E c = 0 := by
  have order := addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors
  have odd : ¬ 2 ∣ (D.map f).index := fun h => P.not_dvd_index (h.trans (Subgroup.index_dvd_of_le covers))
  have cop := (Nat.prime_two.coprime_pow_of_not_dvd (m := n) odd).symm
  have kill := correction_stabilizer_index E c f onto L U V (fun g hg => loc g (leD hg)) ker fixed
  rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono leD : L.map f ≤ D.map f)] at kill
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp ((cop.of_dvd_left order).dvd_of_dvd_mul_right
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill))

/-- The actual orbit size of the correction difference annihilates the class.
Agreement on the intersection makes this orbit factor through the finite quotient. -/
theorem correction_orbit_annihilator (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    {F : Type*} [Group F] [Finite F] (f : Field.absoluteGaloisGroup ℚ →* F)
    (onto : Function.Surjective f) (P : Sylow 2 F) (D : Subgroup (Field.absoluteGaloisGroup ℚ))
    (covers : P.toSubgroup ≤ D.map f) (U V : X E)
    (loc : ∀ g ∈ D, c.val g = (X E).ρ g U-U)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V) :
    let S := Set.range (fun d : D => (X E).ρ d.val (U-V))
    S.Finite ∧ S.ncard • cocycleProjection E c = 0 := by
  classical
  let act : MulAction D (X E) :=
    { smul := fun d x => (X E).ρ d.val x
      one_smul := fun x => by change (X E).ρ 1 x = x; rw [map_one]; rfl
      mul_smul := fun d e x => by change (X E).ρ (d.val*e.val) x = _; rw [map_mul]; rfl }
  let H := MulAction.stabilizer D (U-V)
  let φ := f.comp D.subtype
  have sub : φ.ker ≤ H := by
    intro d hd
    change (X E).ρ d.val (U-V) = U-V
    rw [map_sub]
    have h := (loc d.val d.property).symm.trans (ker d.val hd)
    rw [sub_eq_iff_eq_add.mp h]; abel
  have idx : H.index = (H.map φ).relIndex φ.range := by
    rw [← Subgroup.index_comap,Subgroup.comap_map_eq_self sub]
  have pos : H.index ≠ 0 := by rw [idx]; exact Subgroup.index_ne_zero_of_finite
  have size := MulAction.index_stabilizer D (U-V)
  change H.index = (Set.range (fun d : D => (X E).ρ d.val (U-V))).ncard at size
  refine ⟨Set.finite_of_ncard_pos (Nat.pos_of_ne_zero (size ▸ pos)),?_⟩
  rw [← size,idx]
  let L := H.map D.subtype
  have le : L ≤ D := by rintro _ ⟨d,_,rfl⟩; exact d.property
  have kill := correction_relative_index E c n tors f onto P D L le covers U V loc ker (by
    rintro _ ⟨d,hd,rfl⟩; exact hd)
  simpa only [L,Subgroup.map_map,φ,MonoidHom.range_comp,Subgroup.range_subtype] using kill

/-- After correcting on the kernel, every residual cocycle value is a point
over the quotient field. This applies before choosing a Sylow subgroup. -/
theorem corrected_values_fixed (E : Affine ℚ) (c : selmerCocycles E)
    {F : Type*} [Group F] (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ k ∈ f.ker, c.val k = (X E).ρ k V-V) (g k) (hk : k ∈ f.ker) :
    (X E).ρ k (c.val g - ((X E).ρ g V-V)) = c.val g - ((X E).ρ g V-V) := by
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  obtain ⟨w,_,eval⟩ := IsogenyFiber.subtract_principal E z V
  let d := DescentPrincipal.inhom _ w
  have val (h) : d h = c.val h - ((X E).ρ h V-V) := by
    change DescentPrincipal.inhom _ w h = _
    rw [eval,rep]
  have zero (h) (hh : h ∈ f.ker) : d h = 0 := by rw [val,ker h hh,sub_self]
  have conj : g⁻¹*k*g ∈ f.ker := by
    change f (g⁻¹*k*g) = 1
    simp [show f k = 1 from hk]
  have left := DescentPrincipal.inhom_mul w k g
  have right := DescentPrincipal.inhom_mul w g (g⁻¹*k*g)
  change d (k*g) = d k + (X E).ρ k (d g) at left
  change d (g*(g⁻¹*k*g)) = d g + (X E).ρ g (d (g⁻¹*k*g)) at right
  rw [zero k hk,zero_add] at left
  rw [zero _ conj,map_zero,add_zero,← mul_assoc,mul_inv_cancel_left] at right
  rw [← val]
  exact left.symm.trans right

/-- A torsion-preserving principal correction on the kernel bounds Sha by
the exponent of the fixed dyadic torsion. -/
theorem sha_bound_of_fixed_torsion (E : Affine ℚ) (c : selmerCocycles E) (n m : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ k ∈ f.ker, c.val k = (X E).ρ k V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    (bound : ∀ T : X E, (2^n : ℕ) • T = 0 → (∀ k ∈ f.ker, (X E).ρ k T = T) → m • T = 0) :
    m • cocycleProjection E c = 0 := by
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  apply Subtype.ext
  change m • (cocycleProjection E c).val = 0
  rw [projection_spec E c z rep,← map_nsmul]
  apply DescentPrincipal.π_eq_zero_of_inhom _ (m • V)
  intro g
  have kill : (2^n : ℕ) • c.val g = 0 := congrArg (fun b : selmerCocycles E => b.val g) hc
  have tors : (2^n : ℕ) • (c.val g-((X E).ρ g V-V)) = 0 := by
    rw [nsmul_sub,kill,nsmul_sub,← map_nsmul,rational,sub_self,sub_zero]
  have zero := bound _ tors (corrected_values_fixed E c f V ker g)
  rw [nsmul_sub,nsmul_sub] at zero
  rw [inhom_multiple,rep,map_nsmul]
  exact sub_eq_zero.mp zero

/-- If an automorphism moves all three abscissas of geometric two-torsion,
it fixes no nonzero point at any dyadic depth. -/
theorem no_fixed_dyadic_of_moved_roots (E : Affine ℚ) {a b d : AlgebraicClosure ℚ}
    (roots : BSDResearch.TwoDescent.TwoDivRoots (E.baseChange (AlgebraicClosure ℚ)) a b d)
    (g : Field.absoluteGaloisGroup ℚ) (ha : g.toAlgHom a ≠ a) (hb : g.toAlgHom b ≠ b) (hd : g.toAlgHom d ≠ d)
    (n : ℕ) (T : X E) (kill : (2^n : ℕ) • T = 0) (fixed : (X E).ρ g T = T) : T = 0 := by
  have two (S : X E) (hs : (2 : ℕ) • S = 0) (fix : (X E).ρ g S = S) : S = 0 := by
    rcases BSDResearch.TwoDescent.two_torsion_cases roots two_ne_zero S hs with h|⟨x,y,h,rfl,hx,_⟩
    · exact h
    · change Affine.Point.map (W' := E) g.toAlgHom (.some _ _ h) = .some _ _ h at fix
      rw [Affine.Point.map_some] at fix
      have xx : g.toAlgHom x = x := (Affine.Point.some.inj fix).1
      rcases hx with rfl|rfl|rfl
      · exact (ha xx).elim
      · exact (hb xx).elim
      · exact (hd xx).elim
  induction n generalizing T with
  | zero => simpa using kill
  | succ n ih =>
    rw [pow_succ,mul_smul] at kill
    exact two T (ih _ kill (by rw [map_nsmul,fixed])) fixed

theorem sha_zero_of_kernel_moving_roots (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ k ∈ f.ker, c.val k = (X E).ρ k V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    {a b d : AlgebraicClosure ℚ}
    (roots : BSDResearch.TwoDescent.TwoDivRoots (E.baseChange (AlgebraicClosure ℚ)) a b d)
    (g : Field.absoluteGaloisGroup ℚ) (hg : g ∈ f.ker)
    (ha : g.toAlgHom a ≠ a) (hb : g.toAlgHom b ≠ b) (hd : g.toAlgHom d ≠ d) : cocycleProjection E c = 0 := by
  simpa using sha_bound_of_fixed_torsion E c n 1 hc f V ker rational
    (fun T hT fix => by simpa using no_fixed_dyadic_of_moved_roots E roots g ha hb hd n T hT (fix g hg))

private theorem fixed_coordinate_degree (H : Subgroup (Field.absoluteGaloisGroup ℚ))
    (x : AlgebraicClosure ℚ) (fixed : ∀ g ∈ H, g.toAlgHom x = x) :
    (minpoly ℚ x).natDegree ∣ Module.finrank ℚ (IntermediateField.fixedField H) := by
  let K := IntermediateField.fixedField H
  let t : K := ⟨x,(IntermediateField.mem_fixedField_iff _ _).mpr fixed⟩
  have integ : IsIntegral ℚ t := (isIntegral_algHom_iff K.val K.val.injective).mp
    (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have eq : minpoly ℚ x = minpoly ℚ t := minpoly.algHom_eq K.val K.val.injective t
  rw [eq]
  exact minpoly.degree_dvd integ

private theorem sha_bound_of_point_field (E : Affine ℚ) (c : selmerCocycles E) (n k : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    (exclude : ∀ x y (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      addOrderOf (Affine.Point.some x y h) = 2^(k+1) →
      ¬ IntermediateField.adjoin ℚ {x,y} ≤ IntermediateField.fixedField f.ker) :
    (2^k : ℕ) • cocycleProjection E c = 0 := by
  apply sha_bound_of_fixed_torsion E c n _ hc f V ker rational
  intro T hT fixed
  clear hc rational
  induction n generalizing T with
  | zero => simp [show T = 0 by simpa using hT]
  | succ j ih =>
    have half : (2^j : ℕ) • (2 • T) = 0 := by simpa only [← mul_smul,← pow_succ] using hT
    have small := ih (2 • T) half
      (fun g hg => by rw [map_nsmul,fixed g hg])
    by_contra ne
    have order : addOrderOf T = 2^(k+1) :=
      addOrderOf_eq_prime_pow ne (by simpa only [pow_succ,mul_smul] using small)
    cases T with
    | zero => exact ne (smul_zero _)
    | some x y h =>
      apply exclude x y h order
      apply IntermediateField.adjoin_le_iff.mpr
      have coords (g) (hg : g ∈ f.ker) : g.toAlgHom x = x ∧ g.toAlgHom y = y := by
        have eq := fixed g hg
        change Affine.Point.map (W' := E) g.toAlgHom (.some _ _ h) = .some _ _ h at eq
        erw [Affine.Point.map_some] at eq
        exact Affine.Point.some.inj eq
      intro t ht
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      rcases Set.mem_insert_iff.mp ht with rfl|ht
      · exact fun g hg => (coords g hg).1
      · obtain rfl := Set.mem_singleton_iff.mp ht
        exact fun g hg => (coords g hg).2

/-- The full point-field degree controls a class even when both individual
coordinate degrees divide the correction field degree. -/
theorem sha_bound_of_point_field_degree (E : Affine ℚ) (c : selmerCocycles E) (n k : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    (exclude : ∀ x y (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      addOrderOf (Affine.Point.some x y h) = 2^(k+1) →
      ¬ Module.finrank ℚ (IntermediateField.adjoin ℚ {x,y}) ∣ Module.finrank ℚ (IntermediateField.fixedField f.ker)) :
    (2^k : ℕ) • cocycleProjection E c = 0 := by
  apply sha_bound_of_point_field E c n k hc f V ker rational
  exact fun x y h order incl => exclude x y h order (IntermediateField.finrank_dvd_of_le_right incl)

/-- Testing the two coordinate degrees at one exact torsion order bounds
all dyadic classes admitting a torsion-preserving kernel correction. -/
theorem sha_bound_of_coordinate_degrees (E : Affine ℚ) (c : selmerCocycles E) (n k : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ g ∈ f.ker, c.val g = (X E).ρ g V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    (exclude : ∀ x y (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y),
      addOrderOf (Affine.Point.some x y h) = 2^(k+1) →
      ¬ ((minpoly ℚ x).natDegree ∣ Module.finrank ℚ (IntermediateField.fixedField f.ker) ∧
         (minpoly ℚ y).natDegree ∣ Module.finrank ℚ (IntermediateField.fixedField f.ker))) :
    (2^k : ℕ) • cocycleProjection E c = 0 := by
  apply sha_bound_of_point_field E c n k hc f V ker rational
  intro x y h order incl
  apply exclude x y h order
  have mem := IntermediateField.adjoin_le_iff.mp incl
  constructor
  · exact fixed_coordinate_degree _ x ((IntermediateField.mem_fixedField_iff _ _).mp (mem (by simp)))
  · exact fixed_coordinate_degree _ y ((IntermediateField.mem_fixedField_iff _ _).mp (mem (by simp)))

/-- A field whose degree is prime to three cannot supply any nonzero
dyadic torsion when all three division abscissas have degree three. -/
theorem sha_zero_of_cubic_degree (E : Affine ℚ) (c : selmerCocycles E) (n : ℕ)
    (hc : (2^n : ℕ) • c = 0) {F : Type*} [Group F]
    (f : Field.absoluteGaloisGroup ℚ →* F) (V : X E)
    (ker : ∀ k ∈ f.ker, c.val k = (X E).ρ k V-V)
    (rational : ∀ g, (X E).ρ g ((2^n : ℕ) • V) = (2^n : ℕ) • V)
    {a b d : AlgebraicClosure ℚ}
    (roots : BSDResearch.TwoDescent.TwoDivRoots (E.baseChange (AlgebraicClosure ℚ)) a b d)
    (degrees : ∀ x, x=a ∨ x=b ∨ x=d → (minpoly ℚ x).natDegree = 3)
    (fieldDegree : ¬ 3 ∣ Module.finrank ℚ (IntermediateField.fixedField f.ker)) :
    cocycleProjection E c = 0 := by
  have two (T : X E) (h : (2 : ℕ) • T = 0) (fix : ∀ g ∈ f.ker, (X E).ρ g T = T) : T = 0 := by
    rcases BSDResearch.TwoDescent.two_torsion_cases roots two_ne_zero T h with z|⟨x,y,ns,rfl,hx,_⟩
    · exact z
    · apply False.elim
      apply fieldDegree
      rw [← degrees x hx]
      apply fixed_coordinate_degree
      intro g hg
      have eq := fix g hg
      change Affine.Point.map (W' := E) g.toAlgHom (.some _ _ ns) = .some _ _ ns at eq
      rw [Affine.Point.map_some] at eq
      exact (Affine.Point.some.inj eq).1
  have all (j : ℕ) (T : X E) (h : (2^j : ℕ) • T = 0)
      (fix : ∀ g ∈ f.ker, (X E).ρ g T = T) : T = 0 := by
    induction j generalizing T with
    | zero => simpa using h
    | succ j ih =>
      rw [pow_succ,mul_smul] at h
      exact two T (ih _ h (fun g hg => by rw [map_nsmul,fix g hg])) fix
  simpa using sha_bound_of_fixed_torsion E c n 1 hc f V ker rational
    (fun T h fix => by simpa using all n T h fix)

private theorem closure_galois (K : Type) [Field K] [NumberField K] : IsGalois K (AlgebraicClosure K) := IsGalois.mk

/-- The orbit of a geometric point under the cocycle-twisted action gives
a splitting degree directly, without passing to a normal closure. -/
theorem twisted_orbit_annihilates (E : Affine ℚ) (c : selmerCocycles E) (V : X E) :
    let S := Set.range (fun g => (X E).ρ g V-c.val g)
    S.Finite ∧ S.ncard • cocycleProjection E c = 0 := by
  classical
  obtain ⟨z,_,rep⟩ := (mem_selmerCocycles E _).mp c.property
  have mul (g h) := DescentPrincipal.inhom_mul z g h
  simp only [rep] at mul
  have one : c.val 1 = 0 := by simpa using mul 1 1
  let G := Field.absoluteGaloisGroup ℚ
  let act : MulAction G (X E) :=
    { smul := fun g P => (X E).ρ g P-c.val g
      one_smul := fun P => by change (X E).ρ 1 P-c.val 1 = P; rw [map_one,one,sub_zero]; rfl
      mul_smul := fun g h P => by
        change (X E).ρ (g*h) P-c.val (g*h) = (X E).ρ g ((X E).ρ h P-c.val h)-c.val g
        rw [map_mul,mul,map_sub]
        change (X E).ρ g ((X E).ρ h P)-_ = _
        abel }
  let H := MulAction.stabilizer G V
  have idx := MulAction.index_stabilizer G V
  change H.index = (Set.range (fun g => (X E).ρ g V-c.val g)).ncard at idx
  let : DiscreteTopology (X E) := ⟨rfl⟩
  let : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois ℚ
  let : CompactSpace (Field.absoluteGaloisGroup ℚ) := inferInstanceAs (CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
  have cont : Continuous c.val := rep ▸ DescentPrincipal.continuous_inhom z
  have finite := (isCompact_range ((IsogenyFiber.orbit_continuous E V).sub cont)).finite_of_discrete
  refine ⟨finite,?_⟩
  have pos := (Set.ncard_pos finite).mpr (Set.range_nonempty _)
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (idx.trans_ne pos.ne')
  rw [← idx]
  apply index_kills_principal_restriction E c H V
  intro g hg
  change (X E).ρ g V-c.val g = V at hg
  rw [sub_eq_iff_eq_add.mp hg]; abel

/-- An odd finite invariant set for a two-torsion twist gives a Kummer
witness explicitly: sum the points. The double of the sum is Galois-fixed. -/
theorem odd_twisted_sum (E : Affine ℚ) (c : selmerCocycles E) (hc : (2 : ℕ) • c = 0)
    (S : Finset (X E)) (odd : ¬ 2 ∣ S.card)
    (stable : ∀ g, ∀ T ∈ S, (X E).ρ g T-c.val g ∈ S) :
    let Q := ∑ T : S, T.val
    (∀ g, c.val g = (X E).ρ g Q-Q) ∧ (∀ g, (X E).ρ g (2 • Q) = 2 • Q) := by
  classical
  let Q := ∑ T : S, T.val
  have eq (g) : c.val g = (X E).ρ g Q-Q := by
    let act (T : S) : S := ⟨(X E).ρ g T.val-c.val g,stable g _ T.property⟩
    have inj : Function.Injective act := by
      intro T U h
      have e := congrArg Subtype.val h
      have same : (X E).ρ g T.val = (X E).ρ g U.val := sub_left_injective e
      apply Subtype.ext
      have inv (Z : X E) : (X E).ρ g⁻¹ ((X E).ρ g Z) = Z := by
        change ((X E).ρ g⁻¹ * (X E).ρ g) Z = Z
        rw [← map_mul,inv_mul_cancel,map_one]; rfl
      exact (inv _).symm.trans ((congrArg ((X E).ρ g⁻¹) same).trans (inv _))
    let perm := Equiv.ofBijective act (Finite.injective_iff_bijective.mp inj)
    have sum := Equiv.sum_comp perm (fun T : S => T.val)
    change ∑ T : S, ((X E).ρ g T.val-c.val g) = ∑ T : S, T.val at sum
    rw [Finset.sum_sub_distrib,← map_sum,Finset.sum_const,Finset.card_univ,Fintype.card_coe] at sum
    have card : S.card = 2*(S.card/2)+1 := by omega
    have kill : (2 : ℕ) • c.val g = 0 := congrArg (fun b : selmerCocycles E => b.val g) hc
    have reduce : S.card • c.val g = c.val g := by
      nth_rw 1 [card]
      rw [add_smul,one_smul,mul_comm 2,mul_smul,kill,smul_zero,zero_add]
    rw [reduce] at sum
    change (X E).ρ g Q-c.val g = Q at sum
    rw [sub_eq_iff_eq_add.mp sum]; abel
  refine ⟨eq,fun g => sub_eq_zero.mp ?_⟩
  rw [map_nsmul,← nsmul_sub,← eq]
  exact congrArg (fun b : selmerCocycles E => b.val g) hc

end DyadicDescent
#print axioms DyadicDescent.principal_kernel_two_divisible
#print axioms DyadicDescent.index_kills_principal_restriction
#print axioms DyadicDescent.sylow_restriction_detects
#print axioms DyadicDescent.sylow_lift_correction
#print axioms DyadicDescent.sylow_correction_annihilator
#print axioms DyadicDescent.correction_stabilizer_index
#print axioms DyadicDescent.correction_relative_index
#print axioms DyadicDescent.correction_orbit_annihilator
#print axioms DyadicDescent.corrected_values_fixed
#print axioms DyadicDescent.sha_bound_of_fixed_torsion
#print axioms DyadicDescent.sha_zero_of_kernel_moving_roots
#print axioms DyadicDescent.sha_zero_of_cubic_degree
#print axioms DyadicDescent.sha_bound_of_coordinate_degrees
#print axioms DyadicDescent.sha_bound_of_point_field_degree
#print axioms DyadicDescent.twisted_orbit_annihilates
#print axioms DyadicDescent.odd_twisted_sum

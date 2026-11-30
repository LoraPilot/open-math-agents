import TowerKummer
import InhomogeneousLift
import GeneralIsogenyAdditive
import NativeIsogeny
import DualSha

namespace DyadicDescent
open WeierstrassCurve.Affine IsogenyFiber CategoryTheory TopRep ContRepresentation
open scoped Classical
variable {K : Type} [Field K] [CharZero K]
private abbrev C := AlgebraicClosure K
private noncomputable abbrev A := algebraMap K (C (K := K))

omit [CharZero K] in
private theorem source_bc (a b : K) :
    (descentModel a b).baseChange (AlgebraicClosure K) = descentModel (A a) (A b) := by
  ext <;> simp [descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,A]

private theorem target_bc (a b : K) :
    (descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K) =
      descentModel (-2*A a) ((A a)^2-4*A b) := by
  rw [source_bc]; simp [A, map_ofNat]

variable (a b : K)
private theorem geom_hd (hd : a^2-4*b ≠ 0) : (A a)^2-4*A b ≠ 0 := by
  simpa [A,map_ofNat] using (map_ne_zero (A (K := K))).mpr hd

noncomputable def descentGeometricHom (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ((descentModel a b).baseChange (AlgebraicClosure K)).Point →+
    ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Point :=
  (castPoints (target_bc a b).symm).toAddMonoidHom.comp
    ((descentIsogenyHom _ _ ((map_ne_zero A).mpr hb) (geom_hd a b hd)).comp
      (castPoints (source_bc a b)).toAddMonoidHom)

theorem descentGeometric_surjective (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Function.Surjective (descentGeometricHom a b hb hd) :=
  (castPoints (target_bc a b).symm).surjective.comp
    ((descentIsogeny_surjective _ _ ((map_ne_zero A).mpr hb) (geom_hd a b hd)).comp
      (castPoints (source_bc a b)).surjective)

private theorem hom_apply {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (u v : F) (hv : v ≠ 0) (hd : u^2-4*v ≠ 0) (P) :
    descentIsogenyHom u v hv hd P = descentIsogeny u v hv hd P := rfl

private theorem double_lifts (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) {P Q}
    (h : descentGeometricHom a b hb hd P = descentGeometricHom a b hb hd Q) :
    P+P=Q+Q := by
  let e := castPoints (source_bc a b)
  have hz : descentGeometricHom a b hb hd (P-Q)=0 := by simp [h]
  change castPoints (target_bc a b).symm (descentIsogenyHom _ _ ((map_ne_zero A).mpr hb) (geom_hd a b hd) (e (P-Q)))=0 at hz
  rw [map_eq_zero_iff _ (castPoints _).injective,hom_apply,descentIsogeny_kernel] at hz
  have kill : e (P-Q)+e (P-Q)=0 := by
    rcases hz with h0|hT
    · simp [h0]
    · rw [hT]; apply Point.add_self_of_Y_eq; simp [negY,descentModel]
  have eq : (P-Q)+(P-Q)=0 := e.injective (by simpa using kill)
  exact sub_eq_zero.mp (by convert eq using 1; abel)

theorem descentGeometric_equivariant (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (g : Field.absoluteGaloisGroup K)
    (P : ((descentModel a b).baseChange (AlgebraicClosure K)).Point) :
    descentGeometricHom a b hb hd (Point.map (W' := descentModel a b) g.toAlgHom P) =
      Point.map (W' := descentModel (-2*a) (a^2-4*b)) g.toAlgHom
        (descentGeometricHom a b hb hd P) := by
  cases P with
  | zero => change descentGeometricHom a b hb hd 0 = Point.map (W' := descentModel (-2*a) (a^2-4*b)) g.toAlgHom (descentGeometricHom a b hb hd 0); simp
  | some x y h =>
    simp only [Point.map_some, descentGeometricHom, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, cast_some]
    by_cases hx : x=0
    · subst x; simp [hom_apply,descentIsogeny]
    · have hg := (map_ne_zero g.toAlgHom).mpr hx
      simp [hom_apply,descentIsogeny,hx,hg,cast_some,Point.map_some,A]

noncomputable def descentRepresentationHom (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (descentModel a b).galoisRepresentation ⟶
      (descentModel (-2*a) (a^2-4*b)).galoisRepresentation := by
  let X := (descentModel a b).galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  let cl : X →L[ℤ] (descentModel (-2*a) (a^2-4*b)).galoisRepresentation :=
    ⟨(descentGeometricHom a b hb hd).toIntLinearMap,continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (show X.ρ →ⁱL _ from { toContinuousLinearMap := cl, isIntertwining' := ?_ })
  intro g; ext P; exact descentGeometric_equivariant a b hb hd g P

noncomputable def descentShaHom [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (descentModel a b).tateShafarevich →+ (descentModel (-2*a) (a^2-4*b)).tateShafarevich :=
  shaMorphism (descentRepresentationHom a b hb hd)

/-- The normalized dual sends a point to twice any geometric lift. -/
noncomputable def descentDual (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Point →+
      ((descentModel a b).baseChange (AlgebraicClosure K)).Point := by
  let lift := Function.surjInv (descentGeometric_surjective a b hb hd)
  have spec := Function.rightInverse_surjInv (descentGeometric_surjective a b hb hd)
  exact { toFun := fun Q => lift Q + lift Q
          map_zero' := (double_lifts a b hb hd (P := lift 0) (Q := 0) (by rw [spec,map_zero])).trans (zero_add _)
          map_add' := fun P Q => (double_lifts a b hb hd (P := lift (P+Q)) (Q := lift P + lift Q)
            (by rw [spec,map_add,spec,spec])).trans (by abel) }

theorem descentDual_comp (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (P) :
    descentDual a b hb hd (descentGeometricHom a b hb hd P) = P + P :=
  double_lifts a b hb hd (Function.rightInverse_surjInv (descentGeometric_surjective a b hb hd) _)

noncomputable def descentDualRepresentation (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (descentModel (-2*a) (a^2-4*b)).galoisRepresentation ⟶ (descentModel a b).galoisRepresentation := by
  let X := (descentModel (-2*a) (a^2-4*b)).galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  let cl : X →L[ℤ] (descentModel a b).galoisRepresentation :=
    ⟨(descentDual a b hb hd).toIntLinearMap,continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K)) (show X.ρ →ⁱL _ from
    { toContinuousLinearMap := cl, isIntertwining' := ?_ })
  intro g; ext Q
  obtain ⟨P,rfl⟩ := descentGeometric_surjective a b hb hd Q
  change descentDual a b hb hd (Point.map (W' := descentModel (-2*a) (a^2-4*b)) g.toAlgHom _) =
    Point.map (W' := descentModel a b) g.toAlgHom (descentDual a b hb hd _)
  rw [← descentGeometric_equivariant,descentDual_comp,descentDual_comp,map_add]

noncomputable def descentDualShaHom [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :=
  shaMorphism (descentDualRepresentation a b hb hd)

theorem descent_dual_after_forward [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : (descentModel a b).tateShafarevich) :
    descentDualShaHom a b hb hd (descentShaHom a b hb hd S) = 2 • S :=
  doubling_on_sha _ _ (fun P => descentDual_comp a b hb hd P) S

theorem descent_forward_after_dual [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : (descentModel (-2*a) (a^2-4*b)).tateShafarevich) :
    descentShaHom a b hb hd (descentDualShaHom a b hb hd S) = 2 • S := by
  apply doubling_on_sha
  intro Q
  obtain ⟨P,rfl⟩ := descentGeometric_surjective a b hb hd Q
  change descentGeometricHom a b hb hd (descentDual a b hb hd (descentGeometricHom a b hb hd P)) = _
  rw [descentDual_comp,map_add] <;> rfl

open ContinuousCohomology in
theorem descent_kernel_representative [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : (descentModel a b).tateShafarevich) (kill : descentShaHom a b hb hd S = 0) :
    ∃ z : cocycles (descentModel a b).galoisRepresentation 1, π _ 1 z = S.val ∧
      ∀ g, descentGeometricHom a b hb hd (DescentPrincipal.inhom _ z g) = 0 := by
  let E := descentModel a b
  let X := E.galoisRepresentation
  let Y := (descentModel (-2*a) (a^2-4*b)).galoisRepresentation
  let f : X ⟶ Y := descentRepresentationHom a b hb hd
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective X S.val
  have hz : π Y 1 (cocyclesMap i f 1 z) = 0 := by
    have h := ConcreteCategory.congr_hom (π_map i f 1) z
    change (ContinuousCohomology.map i f 1).hom (π X 1 z) = π Y 1 _ at h
    apply h.symm.trans
    rw [rep]
    have zero := congrArg (fun v : (descentModel (-2*a) (a^2-4*b)).tateShafarevich => v.val) kill
    exact zero
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ hz
  obtain ⟨P,rfl⟩ := descentGeometric_surjective a b hb hd Q
  obtain ⟨w,hw,adjust⟩ := subtract_principal E z P
  refine ⟨w,hw.trans rep,fun g => ?_⟩
  have principal := (inhom_map f z g).symm.trans (hQ g)
  change descentGeometricHom a b hb hd (DescentPrincipal.inhom X z g) = _ at principal
  erw [adjust,map_sub,map_sub,descentGeometric_equivariant,principal,sub_self]

open ContinuousCohomology in
theorem descent_kernel_quadratic [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : (descentModel a b).tateShafarevich) (kill : descentShaHom a b hb hd S = 0) :
    ∃ z : cocycles (descentModel a b).galoisRepresentation 1, π _ 1 z = S.val ∧
      ∃ hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0,
      ∃ r : K, ∃ t : AlgebraicClosure K, r ≠ 0 ∧ t^2=A r ∧
        ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          if g.toAlgHom t=t then 0 else Point.some 0 0 hT := by
  obtain ⟨z,rep,ker⟩ := descent_kernel_representative a b hb hd S kill
  let E := descentModel a b
  have hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0 := by
    rw [show E.baseChange (AlgebraicClosure K) = _ from source_bc a b]
    exact model_smooth _ _ ((map_ne_zero A).mpr hb) (geom_hd a b hd) (by ring)
  have values (g : Field.absoluteGaloisGroup K) : DescentPrincipal.inhom _ z g=0 ∨
      DescentPrincipal.inhom _ z g=Point.some 0 0 hT := by
    let e := castPoints (source_bc a b)
    have zero := ker g
    change castPoints (target_bc a b).symm (descentIsogenyHom _ _ ((map_ne_zero A).mpr hb)
      (geom_hd a b hd) (e (DescentPrincipal.inhom _ z g)))=0 at zero
    rw [map_eq_zero_iff _ (castPoints _).injective,hom_apply,descentIsogeny_kernel] at zero
    rcases zero with hz|ht
    · exact Or.inl (e.injective (hz.trans (map_zero e).symm))
    · exact Or.inr (e.injective (ht.trans (cast_some (source_bc a b) 0 0 hT).symm))
  let T : (E.baseChange (AlgebraicClosure K)).Point := .some 0 0 hT
  let f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → (E.baseChange (AlgebraicClosure K)).Point :=
    fun σ => DescentPrincipal.inhom _ z σ
  have two : T+T=0 := Point.add_of_Y_eq rfl (by simp [E,descentModel,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,WeierstrassCurve.Affine.negY])
  have mul (g h : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : f (g*h)=f g+f h := by
    have eq := DescentPrincipal.inhom_mul z (g : Field.absoluteGaloisGroup K) h
    change f (g*h) = f g + Point.map (W' := E) g.toAlgHom (f h) at eq
    rw [eq]
    congr 1
    rcases values h with h0|h0
    · change f h=0 at h0; rw [h0,map_zero]
    · change f h=T at h0; rw [h0]; simp [T,Point.map_some]
  have closed : IsClosed {g | f g=0} := by
    have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact isClosed_singleton.preimage (DescentPrincipal.continuous_inhom z)
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  obtain ⟨r,t,hr,ht,h⟩ := QuadraticCharacter.realize T two f mul values closed
  exact ⟨z,rep,hT,r,t,hr,ht,h⟩

open ContinuousCohomology in
theorem quadratic_kernel_cocycle (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (r : K) (t : AlgebraicClosure K) (nt : t ≠ 0) (tr : t^2=A r) :
    ∃ hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0,
      ∃ z : cocycles (descentModel a b).galoisRepresentation 1,
        (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          if g.toAlgHom t=t then 0 else Point.some 0 0 hT) ∧
        (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
          (descentRepresentationHom a b hb hd) 1).hom (π _ 1 z) = 0 := by
  let E := descentModel a b
  let X := E.galoisRepresentation
  have hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0 := by
    rw [show E.baseChange (AlgebraicClosure K) = _ from source_bc a b]
    exact model_smooth _ _ ((map_ne_zero A).mpr hb) (geom_hd a b hd) (by ring)
  let T : X := Point.some 0 0 hT
  have two : T+T=0 := Point.add_of_Y_eq rfl (by simp [E,descentModel,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,WeierstrassCurve.Affine.negY])
  let f := fun g : Field.absoluteGaloisGroup K => if g.toAlgHom t=t then (0 : X) else T
  have : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨cont,mul⟩ := QuadraticCharacter.of_root r t tr nt T two
  have fix (g h : Field.absoluteGaloisGroup K) : X.ρ g (f h)=f h := by
    change Point.map (W' := E) g.toAlgHom (f h)=f h
    dsimp only [f]; split
    · exact map_zero _
    · change Point.map (W' := E) g.toAlgHom (.some 0 0 hT)=_
      rw [Point.map_some]; congr 1 <;> exact map_zero _
  let topG : IsTopologicalGroup (Field.absoluteGaloisGroup K) := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨z,val⟩ := @DescentPrincipal.exists_inhom (Field.absoluteGaloisGroup K) _ _ topG X (by infer_instance) f cont (fun g h => by
    rw [fix]; exact mul g h)
  refine ⟨hT,z,val,?_⟩
  let φ := descentRepresentationHom a b hb hd
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let w := cocyclesMap i φ 1 z
  have proj := ConcreteCategory.congr_hom (π_map i φ 1) z
  apply proj.trans
  apply DescentPrincipal.π_eq_zero_of_inhom w 0
  intro g
  rw [inhom_map,val,map_zero,sub_zero]
  change descentGeometricHom a b hb hd (f g)=0
  dsimp only [f]; split
  · exact map_zero _
  · simp [T,descentGeometricHom,cast_some,hom_apply,descentIsogeny]

/-- The image tower starts at index zero or one according to the forward kernel.
In either case its first nonzero class has order two. -/
theorem descent_image_tower [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich) (ns : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (half : ∀ n, 2 • S (n+1) = S n) :
    let f := descentShaHom a b hb hd
    let g := descentDualShaHom a b hb hd
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ f (S k) ≠ 0 ∧ 2 • f (S k) = 0 ∧
      (∀ n, 2 • f (S (k+n+1)) = f (S (k+n))) ∧
      ((k = 0 ∧ g (f (S k)) = 0) ∨ (k = 1 ∧ f (S 0) = 0 ∧ g (f (S k)) = S 0)) := by
  intro f g
  have step (n : ℕ) : 2 • f (S (n+1)) = f (S n) := by rw [←map_nsmul,half]
  by_cases h : f (S 0) = 0
  · have back : g (f (S 1)) = S 0 := (descent_dual_after_forward a b hb hd _).trans (half 0)
    refine ⟨1,Or.inr rfl,?_,(step 0).trans h,fun n => step _,Or.inr ⟨rfl,h,back⟩⟩
    intro z
    exact ns (back.symm.trans (by rw [z,map_zero]))
  · exact ⟨0,Or.inl rfl,h,by rw [←map_nsmul,two,map_zero],fun n => step _,
      Or.inl ⟨rfl,(descent_dual_after_forward a b hb hd _).trans two⟩⟩

theorem descentDual_kernel (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (Q : ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Point)
    (T : ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Nonsingular 0 0) :
    descentDual a b hb hd Q = 0 ↔ Q = 0 ∨ Q = Point.some 0 0 T := by
  obtain ⟨P,rfl⟩ := descentGeometric_surjective a b hb hd Q
  rw [descentDual_comp]
  let e := castPoints (source_bc a b)
  let d := castPoints (target_bc a b).symm
  have nb := (map_ne_zero A).mpr hb
  have nd := geom_hd a b hd
  have nd' : (-2*A a)^2-4*((A a)^2-4*A b) ≠ 0 := by
    rw [show (-2*A a)^2-4*((A a)^2-4*A b)=16*A b by ring]
    exact mul_ne_zero (by norm_num) nb
  have pair : P+P=0 ↔ e P+e P=0 := by rw [←map_add,map_eq_zero_iff _ e.injective]
  rw [pair,←descentIsogeny_twice_kernel _ _ nb nd nd',descentIsogeny_kernel]
  change (_ = 0 ∨ _ = _) ↔ (d (descentIsogeny _ _ nb nd (e P)) = 0 ∨ _)
  have origin : d (.some 0 0 (model_smooth _ _ nd nd' (by ring))) = .some 0 0 T :=
    cast_some ..
  change (_ = 0 ∨ _ = _) ↔ (d _ = 0 ∨ d _ = _)
  rw [←origin,d.injective.eq_iff,map_eq_zero_iff _ d.injective]
  rfl

open ContinuousCohomology in
theorem second_sha_kernel_le_dual [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0) :
    (descentShaHom (-2*a) (a^2-4*b) hd hd').ker ≤ (descentDualShaHom a b hb hd).ker := by
  intro S kill
  obtain ⟨z,rep,hT,r,t,hr,tr,hz⟩ := descent_kernel_quadratic (-2*a) (a^2-4*b) hd hd' S kill
  let φ := descentDualRepresentation a b hb hd
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  apply Subtype.ext
  change (ContinuousCohomology.map i φ 1).hom S.val = 0
  rw [←rep]
  apply (ConcreteCategory.congr_hom (π_map i φ 1) z).trans
  apply DescentPrincipal.π_eq_zero_of_inhom _ 0
  intro g
  rw [map_zero,sub_zero]
  apply (inhom_map φ z g).trans
  change descentDual a b hb hd (DescentPrincipal.inhom _ z _) = 0
  apply (descentDual_kernel a b hb hd _ hT).mpr
  rw [hz]; split <;> simp

theorem descentDual_surjective [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Function.Surjective (descentDual a b hb hd) := by
  let E := descentModel a b
  have disc : E.Δ = 16*b^2*(a^2-4*b) := by
    simp [E,descentModel,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  let _ : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (disc ▸
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) hd)⟩
  intro P
  obtain ⟨Q,h⟩ := geometric_half E P
  exact ⟨descentGeometricHom a b hb hd Q,(descentDual_comp a b hb hd Q).trans h⟩

theorem dual_sha_kernel_eq_second [NumberField K] (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0) :
    (descentDualShaHom a b hb hd).ker = (descentShaHom (-2*a) (a^2-4*b) hd hd').ker := by
  apply le_antisymm _ (second_sha_kernel_le_dual a b hb hd hd')
  apply sha_kernel_le_of_geometric (descentDualRepresentation a b hb hd)
    (descentRepresentationHom (-2*a) (a^2-4*b) hd hd') (descentDual_surjective a b hb hd)
  intro P hP
  let E := descentModel (-2*a) (a^2-4*b)
  have hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0 := by
    rw [show E.baseChange (AlgebraicClosure K) = _ from source_bc _ _]
    exact model_smooth _ _ ((map_ne_zero A).mpr hd) (geom_hd _ _ hd') (by ring)
  rcases (descentDual_kernel a b hb hd P hT).mp hP with h|h
  · subst P; exact map_zero _
  · subst P
    change descentGeometricHom _ _ hd hd' (.some 0 0 hT) = 0
    simp [descentGeometricHom,cast_some,hom_apply,descentIsogeny]

end DyadicDescent
#print axioms DyadicDescent.descentShaHom
#print axioms DyadicDescent.descentGeometric_surjective
#print axioms DyadicDescent.descentDualShaHom
#print axioms DyadicDescent.descent_dual_after_forward
#print axioms DyadicDescent.descent_forward_after_dual
#print axioms DyadicDescent.descent_kernel_representative
#print axioms DyadicDescent.descent_kernel_quadratic
#print axioms DyadicDescent.quadratic_kernel_cocycle
#print axioms DyadicDescent.descent_image_tower
#print axioms DyadicDescent.descentDual_kernel
#print axioms DyadicDescent.second_sha_kernel_le_dual
#print axioms DyadicDescent.descentDual_surjective
#print axioms DyadicDescent.dual_sha_kernel_eq_second

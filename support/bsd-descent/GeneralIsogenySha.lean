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

end DyadicDescent
#print axioms DyadicDescent.descentShaHom
#print axioms DyadicDescent.descentGeometric_surjective
#print axioms DyadicDescent.descentDualShaHom
#print axioms DyadicDescent.descent_dual_after_forward
#print axioms DyadicDescent.descent_forward_after_dual
#print axioms DyadicDescent.descent_kernel_representative

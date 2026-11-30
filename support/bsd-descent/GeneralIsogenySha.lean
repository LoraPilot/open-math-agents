import GeneralIsogenyAdditive
import NativeIsogeny
import ShaMorphism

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

end DyadicDescent
#print axioms DyadicDescent.descentShaHom
#print axioms DyadicDescent.descentGeometric_surjective

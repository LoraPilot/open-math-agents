import CubicRestrictionLift

/-! Geometric coefficients for cubic conjugation on the rational model. -/
namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber
open scoped Classical

theorem cubic_point_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ (σ x)) = x) :
    let X := (E.baseChange K).galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : X →+ X) (a : Field.absoluteGaloisGroup K),
      (∀ g P, f (X.ρ (φ g) P) = X.ρ g (f P)) ∧
      (∀ P, f (f (f P)) = X.ρ a P) ∧ (∀ g, a * φ (φ (φ g)) = g * a) := by
  intro X φ
  obtain ⟨j,a,_,comm,cube,inner⟩ := cubic_restriction_lift σ period
  let L := AlgebraicClosure K
  have eq : E.baseChange L = (E.baseChange K).baseChange L :=
    (congrArg E.map (IsScalarTower.algebraMap_eq ℚ K L)).trans
      (WeierstrassCurve.map_map E (algebraMap ℚ K) (algebraMap K L)).symm
  let c := castPoints eq
  let t := Point.map (W' := E) j.toAlgHom
  let f : X →+ X := c.toAddMonoidHom.comp (t.comp c.symm.toAddMonoidHom)
  have fc (P) : f (c P) = c (t P) := congrArg (fun y => c (t y)) (c.symm_apply_apply P)
  have act (g : Field.absoluteGaloisGroup K) (P : (E.baseChange L).Point) :
      X.ρ g (c P) = c (Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom P) := by
    change Point.map (W' := E.baseChange K) g.toAlgHom (castPoints eq P) = castPoints eq (Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom P)
    cases P with
    | zero =>
      change Point.map (W' := E.baseChange K) g.toAlgHom (c 0) = c (Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom 0)
      rw [map_zero c, map_zero, map_zero, map_zero]
    | some x y h => simp only [Point.map_some,cast_some]; rfl
  refine ⟨f,a,?_,?_,inner⟩
  · intro g P
    obtain ⟨Q,rfl⟩ := c.surjective P
    rw [act,fc,fc,act]
    apply c.injective.eq_iff.mpr
    cases Q with
    | zero => rfl
    | some x y h => exact (Point.some.injEq ..).mpr ⟨comm g x,comm g y⟩
  · intro P
    obtain ⟨Q,rfl⟩ := c.surjective P
    rw [fc,fc,fc,act]
    apply c.injective.eq_iff.mpr
    cases Q with
    | zero => rfl
    | some x y h => exact (Point.some.injEq ..).mpr ⟨cube x,cube y⟩

end DyadicDescent
#print axioms DyadicDescent.cubic_point_transport

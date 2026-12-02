import CubicShaTransport
import QuadraticTraceTower

/-! Quadratic conjugation acts involutively on Sha of a rational curve. -/
namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber CategoryTheory ContinuousCohomology TopRep ContRepresentation
open scoped Classical

private theorem quadratic_restriction_lift {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ x) = x) :
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (j : AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K) (a : Field.absoluteGaloisGroup K),
      (∀ x, j (algebraMap K _ x) = algebraMap K _ (σ x)) ∧
      (∀ (g : Field.absoluteGaloisGroup K) x, j ((φ g).toAlgHom x) = g.toAlgHom (j x)) ∧
      (∀ x, j (j x) = a.toAlgHom x) ∧ (∀ g, a * φ (φ g) = g * a) := by
  intro φ
  obtain ⟨b,hb,comm⟩ := IsogenyFiber.restriction_embedding σ.toRingHom
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := Algebra.IsAlgebraic.trans ℚ K _
  let j := AlgEquiv.ofBijective b.toRatAlgHom
    ((inferInstance : Algebra.IsAlgebraic ℚ (AlgebraicClosure K)).algHom_bijective₂
      b.toRatAlgHom (AlgHom.id ℚ _)).1
  let a : Field.absoluteGaloisGroup K :=
    { j.trans j with
      commutes' := fun x => by
        change b (b (algebraMap K _ x)) = _
        rw [hb,hb]
        exact congrArg (algebraMap K _) (period x) }
  refine ⟨j,a,hb,comm,fun _ => rfl,fun g => ?_⟩
  apply AlgEquiv.ext
  intro x
  change b (b ((φ (φ g)).toAlgHom x)) = g.toAlgHom (b (b x))
  exact (congrArg b (comm (φ g) x)).trans (comm g (b x))

private theorem quadratic_point_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ x) = x) :
    let X := (E.baseChange K).galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : X →+ X) (a : Field.absoluteGaloisGroup K),
      (∀ g P, f (X.ρ (φ g) P) = X.ρ g (f P)) ∧
      (∀ P, f (f P) = X.ρ a P) ∧ (∀ g, a * φ (φ g) = g * a) := by
  intro X φ
  obtain ⟨j,a,_,comm,square,inner⟩ := quadratic_restriction_lift σ period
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
    rw [fc,fc,act]
    apply c.injective.eq_iff.mpr
    cases Q with
    | zero => rfl
    | some x y h => exact (Point.some.injEq ..).mpr ⟨square x,square y⟩

private theorem quadratic_cohomology_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ x) = x) :
    let X := (E.baseChange K).galoisRepresentation
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ f : res φ.toMonoidHom X ⟶ X, let T := (ContinuousCohomology.map φ f 1).hom
      ∀ x, T (T x) = x := by
  intro X φ
  obtain ⟨p,a,comm,square,inner⟩ := quadratic_point_transport E σ period
  let Y := res φ.toMonoidHom X
  have : DiscreteTopology Y := ⟨rfl⟩
  let cl : Y →L[ℤ] X := ⟨p.toIntLinearMap, continuous_of_discreteTopology⟩
  let f : Y ⟶ X := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
    (show Y.ρ →ⁱL X.ρ from {
      toContinuousLinearMap := cl
      isIntertwining' := fun g => by
        ext P
        exact comm g P })
  refine ⟨f,fun x => ?_⟩
  let f₂ := (resFunctor φ.toMonoidHom).map f ≫ f
  have eq := DescentPrincipal.inner_restriction_class X (φ.comp φ) f₂ a inner square x
  change (ContinuousCohomology.map (φ.comp φ) ((resFunctor φ.toMonoidHom).map f ≫ f) 1).hom x = x at eq
  erw [ContinuousCohomology.map_comp φ φ f f 1] at eq
  exact eq

theorem quadratic_sha_transport (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ x) = x) :
    let D := E.baseChange K
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
        ∀ x, T (T x) = x := by
  intro D φ
  obtain ⟨f,second⟩ := quadratic_cohomology_transport E σ period
  let R := (ContinuousCohomology.map φ f 1).hom.toAddMonoidHom
  have mem (x : D.tateShafarevich) : R x.val ∈ D.tateShafarevich := by
    let : Algebra K K := σ.toRingHom.toAlgebra
    exact restriction_mem_sha D D f x
  let T := (R.comp D.tateShafarevich.subtype).codRestrict _ mem
  exact ⟨f,T,fun _ => rfl,fun x => Subtype.ext (second x.val)⟩

/-- A tower over the quadratic field produces an invariant or anti-invariant
tower for its cohomological conjugation action. -/
theorem quadratic_sha_tower_sign (E : Affine ℚ) {K : Type} [Field K] [NumberField K]
    (σ : K ≃ₐ[ℚ] K) (period : ∀ x, σ (σ x) = x) :
    let D := E.baseChange K
    let φ := Field.absoluteGaloisGroup.map σ.toRingHom
    ∃ (f : res φ.toMonoidHom D.galoisRepresentation ⟶ D.galoisRepresentation)
      (T : D.tateShafarevich →+ D.tateShafarevich),
      (∀ x, (T x).val = (ContinuousCohomology.map φ f 1).hom x.val) ∧
      ∀ S : ℕ → D.tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
        (∀ n, 2 • S (n+1) = S n) →
        ∃ U : ℕ → D.tateShafarevich, U 0 ≠ 0 ∧ 2 • U 0 = 0 ∧
          (∀ n, 2 • U (n+1) = U n) ∧
          ((∀ n, T (U n) = U n) ∨ ∀ n, T (U n) = -U n) := by
  intro D φ
  obtain ⟨f,T,compat,inv⟩ := quadratic_sha_transport E σ period
  refine ⟨f,T,compat,fun S nz two half => ?_⟩
  obtain ⟨g,j,_,ng,tg,step,sign⟩ := quadratic_trace_tower T inv S nz two half
  refine ⟨fun n => g (S (j+n)),by simpa using ng,by simpa using tg,step,?_⟩
  exact sign.imp (fun h n => (h _).2) (fun h n => (h _).2)

end DyadicDescent
#print axioms DyadicDescent.quadratic_sha_transport
#print axioms DyadicDescent.quadratic_sha_tower_sign

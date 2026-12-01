import IteratedRestriction
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
import RestrictionDescent
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace DyadicDescent

/-- Compare the global embeddings selected by the two paths through a
completion tower. The same automorphism intertwines both restriction maps. -/
theorem conjugacy_of_compatible_embeddings {K A B H : Type*}
    [Field K] [Field A] [Field B] [Algebra K A] [Algebra K B] [Normal K A] [Group H]
    (i j : A →ₐ[K] B) (s t : H →* (A ≃ₐ[K] A)) (u : H →* (B ≃ₐ[K] B))
    (hs : ∀ h x, i (s h x) = u h (i x))
    (ht : ∀ h x, j (t h x) = u h (j x)) :
    ∃ g : A ≃ₐ[K] A, (∀ x, j (g x) = i x) ∧ ∀ h, t h * g = g * s h := by
  letI : Algebra A B := j.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  let g := i.restrictNormal' A
  have hg (x : A) : j (g x) = i x := i.restrictNormal_commutes A x
  refine ⟨g,hg,fun h => ?_⟩
  ext x
  apply j.injective
  change j (t h (g x)) = j (g (s h x))
  rw [ht,hg,hg,hs]

end DyadicDescent
#print axioms DyadicDescent.conjugacy_of_compatible_embeddings

namespace DyadicDescent

/-- The two restriction paths from a common overfield to the rationals
are conjugate even when all four algebraic-closure embeddings were
chosen independently. -/
theorem rational_restriction_square {K V W : Type} [Field K] [Field V] [Field W]
    [CharZero K] [CharZero V] [CharZero W] (k : K →+* W) (v : V →+* W) :
    let S := (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom.comp
      (Field.absoluteGaloisGroup.map k).toMonoidHom
    let T := (Field.absoluteGaloisGroup.map (algebraMap ℚ V)).toMonoidHom.comp
      (Field.absoluteGaloisGroup.map v).toMonoidHom
    ∃ g : Field.absoluteGaloisGroup ℚ, ∀ h, T h * g = g * S h := by
  intro S T
  letI : Normal ℚ (AlgebraicClosure ℚ) := by
    have h (F : Type) [Field F] [CharZero F] : IsGalois F (AlgebraicClosure F) := IsGalois.mk
    exact (h ℚ).2
  obtain ⟨a,_,ha⟩ := IsogenyFiber.restriction_embedding (algebraMap ℚ K)
  obtain ⟨b,_,hb⟩ := IsogenyFiber.restriction_embedding k
  obtain ⟨c,_,hc⟩ := IsogenyFiber.restriction_embedding (algebraMap ℚ V)
  obtain ⟨d,_,hd⟩ := IsogenyFiber.restriction_embedding v
  let u : Field.absoluteGaloisGroup W →* (AlgebraicClosure W ≃ₐ[ℚ] AlgebraicClosure W) :=
    { toFun := fun h => h.restrictScalars ℚ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨g,_,e⟩ := conjugacy_of_compatible_embeddings (b.comp a).toRatAlgHom
    (d.comp c).toRatAlgHom S T u (fun h x => by
      change b (a ((S h).toAlgHom x)) = h.toAlgHom (b (a x))
      exact (congrArg b (ha _ x)).trans (hb h (a x))) (fun h x => by
      change d (c ((T h).toAlgHom x)) = h.toAlgHom (d (c x))
      exact (congrArg d (hc _ x)).trans (hd h (c x)))
  exact ⟨g,e⟩

end DyadicDescent
#print axioms DyadicDescent.rational_restriction_square

namespace DescentPrincipal
open TopRep ContRepresentation ContinuousCohomology

/-- Changing the embedding of a local decomposition subgroup conjugates its
principal witness, with an additive correction given by the global cocycle. -/
theorem principal_on_conjugate {k G H : Type*} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    {X : TopRep k G} (z : cocycles X 1) (s t : H →* G) (g : G)
    (comm : ∀ h, t h * g = g * s h) (Q : X)
    (principal : ∀ h, inhom X z (s h) = X.ρ (s h) Q - Q) (h : H) :
    inhom X z (t h) = X.ρ (t h) (X.ρ g Q - inhom X z g) -
      (X.ρ g Q - inhom X z g) := by
  have eq := (inhom_mul z (t h) g).symm.trans
    ((congrArg (inhom X z) (comm h)).trans (inhom_mul z g (s h)))
  have act : X.ρ (t h) (X.ρ g Q) = X.ρ g (X.ρ (s h) Q) := by
    change (X.ρ (t h) * X.ρ g) Q = (X.ρ g * X.ρ (s h)) Q
    rw [← map_mul, ← map_mul, comm]
  rw [principal, map_sub] at eq
  rw [map_sub, act]
  exact (eq_sub_iff_add_eq.mpr eq).trans (by abel)

end DescentPrincipal
#print axioms DescentPrincipal.principal_on_conjugate
namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve

/-- A rational local witness at V yields a witness after restriction through K
for any completion W admitting both maps. -/
theorem principal_after_completion_square (E : Affine ℚ) (z : cocycles E.galoisRepresentation 1)
    {K V W : Type} [Field K] [Field V] [Field W] [CharZero K] [CharZero V] [CharZero W]
    (k : K →+* W) (v : V →+* W) (Q : E.galoisRepresentation)
    (hq : ∀ s : Field.absoluteGaloisGroup V,
      let h := Field.absoluteGaloisGroup.map (algebraMap ℚ V) s
      DescentPrincipal.inhom _ z h = E.galoisRepresentation.ρ h Q - Q) :
    ∃ P : E.galoisRepresentation, ∀ s : Field.absoluteGaloisGroup W,
      let h := Field.absoluteGaloisGroup.map (algebraMap ℚ K) (Field.absoluteGaloisGroup.map k s)
      DescentPrincipal.inhom _ z h = E.galoisRepresentation.ρ h P - P := by
  obtain ⟨g,comm⟩ := rational_restriction_square v k
  refine ⟨E.galoisRepresentation.ρ g Q - DescentPrincipal.inhom _ z g, fun s => ?_⟩
  exact DescentPrincipal.principal_on_conjugate z _ _ g comm Q
    (fun s => hq (Field.absoluteGaloisGroup.map v s)) s

end DyadicDescent
#print axioms DyadicDescent.principal_after_completion_square
namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve TopRep

/-- Local triviality at the rational place survives the other path around
the completion square on registered continuous cohomology. -/
theorem restriction_square_local_zero (E : Affine ℚ) (z : cocycles E.galoisRepresentation 1)
    {K V W : Type} [Field K] [Field V] [Field W] [CharZero K] [CharZero V] [CharZero W]
    (k : K →+* W) (v : V →+* W)
    (hz : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ V))
      (𝟙 _) 1).hom (π _ 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map k) (𝟙 _) 1).hom
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
        (𝟙 _) 1).hom (π _ 1 z)) = 0 := by
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero _ z hz
  obtain ⟨P,hP⟩ := principal_after_completion_square E z k v Q hQ
  exact DescentPrincipal.iterated_restriction_zero E.galoisRepresentation
    (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) (Field.absoluteGaloisGroup.map k) z P hP

end DyadicDescent
#print axioms DyadicDescent.restriction_square_local_zero

namespace DyadicDescent
open NumberField IsDedekindDomain HeightOneSpectrum

/-- Embed the rational completion below a finite place into the
corresponding number-field completion. -/
theorem finite_completion_below (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let v := w.under (𝓞 ℚ)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := uniformContinuous_algebraMap_liesOver ℚ K v w
  let f := UniformSpace.Completion.mapRingHom _ hc.continuous
  exact ⟨v, ⟨((adicCompletion.equiv K w).symm.toRingHom.comp f).comp
    (adicCompletion.equiv ℚ v).toRingHom⟩⟩

end DyadicDescent
#print axioms DyadicDescent.finite_completion_below
namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain

/-- Every infinite place lies above its restriction and the completion map
is the one induced by that inclusion. -/
theorem infinite_completion_below (K : Type) [Field K] [NumberField K]
    (w : InfinitePlace K) :
    ∃ v : InfinitePlace ℚ, Nonempty (v.Completion →+* w.Completion) := by
  let v := w.comap (algebraMap ℚ K)
  letI : w.LiesOver v := ⟨rfl⟩
  exact ⟨v, ⟨NumberField.LiesOver.completionMap (v := v) (w := w)⟩⟩

end DyadicDescent

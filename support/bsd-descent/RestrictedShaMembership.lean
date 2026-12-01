import LocalRestrictionSquare
namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve NumberField IsDedekindDomain
private theorem local_zero_of_place_map (E : Affine ℚ) (z : cocycles E.galoisRepresentation 1)
    {K V W : Type} [Field K] [Field V] [Field W] [CharZero K] [CharZero V] [CharZero W]
    (k : K →+* W) (v : V →+* W) (f : ℚ →+* V)
    (hf : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f) (𝟙 _) 1).hom (π _ 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map k) (𝟙 _) 1).hom
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
        (𝟙 _) 1).hom (π _ 1 z)) = 0 := by
  have eq : f = algebraMap ℚ V := Subsingleton.elim _ _
  subst f
  exact restriction_square_local_zero E z k v hf

set_option maxHeartbeats 1600000 in
/-- Absolute restriction of a rational Sha representative satisfies both
local conditions on the restricted geometric-point representation. -/
theorem restricted_class_locally_trivial (E : Affine ℚ) (K : Type) [Field K] [NumberField K]
    (z : cocycles E.galoisRepresentation 1) (hz : π _ 1 z ∈ E.tateShafarevich) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let X := TopRep.res φ.toMonoidHom E.galoisRepresentation
    (ContinuousCohomology.map φ (𝟙 _) 1).hom (π _ 1 z) ∈
      (ContinuousCohomology.tateShafarevich (fun w : InfinitePlace K => w.Completion) X 1 ⊓
       ContinuousCohomology.tateShafarevich
         (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) X 1) := by
  constructor
  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, ⟨e⟩⟩ := infinite_completion_below K w
    letI : CharZero v.Completion := Algebra.charZero_of_charZero ℚ _
    letI : CharZero w.Completion := Algebra.charZero_of_charZero K _
    have hv := (ContinuousCohomology.mem_tateShafarevich (fun v : InfinitePlace ℚ => v.Completion) E.galoisRepresentation 1 (π _ 1 z)).mp hz.1 v
    exact local_zero_of_place_map E z (algebraMap K w.Completion) e _ hv

  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v, ⟨e⟩⟩ := finite_completion_below K w
    letI : CharZero (v.adicCompletion ℚ) := Algebra.charZero_of_charZero ℚ _
    letI : CharZero (w.adicCompletion K) := Algebra.charZero_of_charZero K _
    have hv := (ContinuousCohomology.mem_tateShafarevich (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) E.galoisRepresentation 1 (π _ 1 z)).mp hz.2 v
    exact local_zero_of_place_map E z (algebraMap K (w.adicCompletion K)) e _ hv


end DyadicDescent
#print axioms DyadicDescent.restricted_class_locally_trivial

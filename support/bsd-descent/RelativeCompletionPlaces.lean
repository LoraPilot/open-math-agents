import RelativeLocalSquare

namespace DyadicDescent
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField.LiesOver

variable (F K : Type) [Field F] [Field K] [Algebra F K]

theorem infinite_completion_square (w : InfinitePlace K) :
    ∃ (v : InfinitePlace F) (e : v.Completion →+* w.Completion),
      (algebraMap K w.Completion).comp (algebraMap F K) =
        e.comp (algebraMap F v.Completion) := by
  let v := w.comap (algebraMap F K)
  let : w.LiesOver v := ⟨rfl⟩
  refine ⟨v, algebraMap _ _, ?_⟩
  apply RingHom.ext
  intro x
  exact (NumberField.LiesOver.completionMap_coe (v := v) (w := w) (WithAbs.toAbs v.1 x)).symm

variable [NumberField F] [NumberField K]

theorem finite_completion_square (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (v : HeightOneSpectrum (𝓞 F)) (e : v.adicCompletion F →+* w.adicCompletion K),
      (algebraMap K (w.adicCompletion K)).comp (algebraMap F K) =
        e.comp (algebraMap F (v.adicCompletion F)) := by
  let v := w.under (𝓞 F)
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hc := uniformContinuous_algebraMap_liesOver F K v w
  let f := UniformSpace.Completion.mapRingHom _ hc.continuous
  refine ⟨v, ((adicCompletion.equiv K w).symm.toRingHom.comp f).comp
    (adicCompletion.equiv F v).toRingHom, ?_⟩
  ext x
  exact (UniformSpace.Completion.map_coe hc _).symm

open CategoryTheory ContinuousCohomology WeierstrassCurve

theorem relative_restricted_class_locally_trivial (E : Affine F)
    (z : cocycles E.galoisRepresentation 1) (hz : π _ 1 z ∈ E.tateShafarevich) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap F K)
    let X := TopRep.res φ.toMonoidHom E.galoisRepresentation
    (ContinuousCohomology.map φ (𝟙 _) 1).hom (π _ 1 z) ∈
      (ContinuousCohomology.tateShafarevich (fun w : InfinitePlace K => w.Completion) X 1 ⊓
       ContinuousCohomology.tateShafarevich
         (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) X 1) := by
  constructor
  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v,e,comm⟩ := infinite_completion_square F K w
    let : CharZero v.Completion := Algebra.charZero_of_charZero F _
    let : CharZero w.Completion := Algebra.charZero_of_charZero K _
    have hv := (ContinuousCohomology.mem_tateShafarevich (fun v : InfinitePlace F => v.Completion) E.galoisRepresentation 1 (π _ 1 z)).mp hz.1 v
    exact relative_square_local_zero E z _ _ (algebraMap K w.Completion) e comm hv

  · apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro w
    obtain ⟨v,e,comm⟩ := finite_completion_square F K w
    let : CharZero (v.adicCompletion F) := Algebra.charZero_of_charZero F _
    let : CharZero (w.adicCompletion K) := Algebra.charZero_of_charZero K _
    have hv := (ContinuousCohomology.mem_tateShafarevich (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F) E.galoisRepresentation 1 (π _ 1 z)).mp hz.2 v
    exact relative_square_local_zero E z _ _ (algebraMap K (w.adicCompletion K)) e comm hv


end DyadicDescent
#print axioms DyadicDescent.finite_completion_square
#print axioms DyadicDescent.infinite_completion_square
#print axioms DyadicDescent.relative_restricted_class_locally_trivial

import TangentQuadraticLift
import LocalTangentRestriction
import QuarticShaMembership

/-! One global tangent twist with regular charts at every place defines a Sha class. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical Valued

def HasRegularTangentChart {K : Type} [Field K] (V : Type) [Field V] [Algebra K V]
    (a b r X Y Z c : K) : Prop :=
  let j := algebraMap K V
  ∃ u w s h : V, s ≠ 0 ∧ AffineTangentChart (j a) (j b) (j r) (j X) (j Y) (j Z) (j c) u w s h

theorem tangent_mem_sha_of_regular_charts {K : Type} [Field K] [NumberField K]
    (a b r X Y Z c : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (nm : 2*b*Y*c ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (nr : r ≠ 0) (nz : Z ≠ 0) (t B v : AlgebraicClosure K)
    (inf : ∀ p : InfinitePlace K, HasRegularTangentChart p.Completion a b r X Y Z c)
    (fin : ∀ p : HeightOneSpectrum (𝓞 K), HasRegularTangentChart (p.adicCompletion K) a b r X Y Z c) :
    let A := algebraMap K (AlgebraicClosure K)
    let E := descentModel (-2*a) (a^2-4*b)
    t^2=A r → B^2=A b → v^2=A b*(A X+t*A Z)*A c →
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (hU : (E.baseChange (AlgebraicClosure K)).Nonsingular (A a+2*B) 0)
      (z : cocycles E.galoisRepresentation 1),
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t (A (2*b*Y*c)) B v (.some 0 0 hT) (.some (A a+2*B) 0 hU) g) →
      π _ 1 z ∈ E.tateShafarevich := by
  intro A E tr Br vr hT hU z hz
  let infChar (p : InfinitePlace K) : CharZero p.Completion := Algebra.charZero_of_charZero K _
  let finChar (p : HeightOneSpectrum (𝓞 K)) : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
  constructor
  all_goals
    apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
    intro p
  · obtain ⟨u,w,s,h,ns,chart⟩ := inf p
    let _ : NontriviallyNormedField p.Completion := {
      (inferInstance : NormedField p.Completion) with
      non_trivial := by
        refine ⟨((WithAbs.equiv p.1).symm (2 : K) : p.Completion),?_⟩
        rw [InfinitePlace.Completion.norm_coe, RingEquiv.apply_symm_apply]
        have h := p.map_natCast 2
        norm_num at h ⊢
        linarith }
    have dense : DenseRange (algebraMap K p.Completion) := by
      apply (InfinitePlace.Completion.denseRange_coe p).mono
      rintro _ ⟨y,rfl⟩
      exact ⟨WithAbs.equiv p.1 y,rfl⟩
    exact local_regular_tangent_restriction_zero dense a b r X Y Z c hb hd nm base nr nz
      u w s h t B v ns tr Br vr chart hT hU z hz
  · obtain ⟨u,w,s,h,ns,chart⟩ := fin p
    exact local_regular_tangent_restriction_zero (p.denseRange_algebraMap K) a b r X Y Z c hb hd nm base nr nz
      u w s h t B v ns tr Br vr chart hT hU z hz

theorem tangent_sha_lift {K : Type} [Field K] [NumberField K] (a b r X Y Z c : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t B v : AlgebraicClosure K)
    (nt : t ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (tr : t^2=algebraMap K _ r)
    (Br : B^2=algebraMap K _ b)
    (vr : v^2=algebraMap K _ b*(algebraMap K _ X+t*algebraMap K _ Z)*algebraMap K _ c)
    (base : X^2=4*b*Y^2+r*Z^2) (nm : 2*b*Y*c ≠ 0)
    (nz : Z ≠ 0) (nr : r ≠ 0)
    (inf : ∀ p : InfinitePlace K, HasRegularTangentChart p.Completion a b r X Y Z c)
    (fin : ∀ p : HeightOneSpectrum (𝓞 K), HasRegularTangentChart (p.adicCompletion K) a b r X Y Z c)
    (hP : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (q : cocycles (descentModel a b).galoisRepresentation 1)
    (hq : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ q g =
      if g.toAlgHom t=t then 0 else Point.some 0 0 hP) :
    ∃ W : (descentModel (-2*a) (a^2-4*b)).tateShafarevich,
      (descentDualShaHom a b hb hd W).val = π _ 1 q := by
  let A := algebraMap K (AlgebraicClosure K)
  obtain ⟨hT,hU,z,hz⟩ := tangent_isogenous_cocycle a b r X Y Z c hb hd t B v nt nB nv tr Br vr base nm
  obtain ⟨_,_,_,twoU,_⟩ := tangent_geometric_sign_generators a b hb hd B Br
  have nx : A a + 2*B ≠ 0 := by
    intro h
    have h' : A a = -(2*B) := eq_neg_of_add_eq_zero_left h
    have d : (A a)^2 - 4*A b ≠ 0 := by simpa [A,map_ofNat] using (map_ne_zero A).mpr hd
    apply d
    rw [h', ←Br]
    ring
  have mem := tangent_mem_sha_of_regular_charts a b r X Y Z c hb hd nm base nr nz t B v inf fin tr Br vr hT hU z hz
  refine ⟨⟨_,mem⟩,tangent_dual_class a b hb hd t _ B v _ _ _ ?_ ?_ z q hz hq⟩
  · exact (descentDual_kernel a b hb hd _ hT).mpr (Or.inr rfl)
  · apply tangent_dual_projection hb hd _ hT hP (by intro h; cases h) _ twoU
    intro eq
    exact nx ((Point.some.injEq ..).mp eq).1

end DyadicDescent
#print axioms DyadicDescent.tangent_mem_sha_of_regular_charts

#print axioms DyadicDescent.tangent_sha_lift

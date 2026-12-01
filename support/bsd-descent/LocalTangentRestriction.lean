import RegularTangentRestriction

/-! A regular tangent chart over the completion kills the local tangent class. -/
namespace DyadicDescent
open WeierstrassCurve Affine CategoryTheory ContinuousCohomology
open scoped Classical

theorem local_regular_tangent_restriction_zero {K V : Type} [Field K] [CharZero K] [NontriviallyNormedField V] [CompleteSpace V] [CharZero V] [Algebra K V]
    (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (nm : 2*b*Y*c ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (nr : r ≠ 0) (nz : Z ≠ 0) (u w s h : V) (t B v : AlgebraicClosure K) (ns : s ≠ 0) :
    let A := algebraMap K (AlgebraicClosure K)
    let E := descentModel (-2*a) (a^2-4*b)
    let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
    t^2=A r → B^2=A b → v^2=A b*(A X+t*A Z)*A c →
    let j := algebraMap K V
    AffineTangentChart (j a) (j b) (j r) (j X) (j Y) (j Z) (j c) u w s h →
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (hU : (E.baseChange (AlgebraicClosure K)).Nonsingular (A a+2*B) 0)
      (z : cocycles E.galoisRepresentation 1),
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t (A (2*b*Y*c)) B v (.some 0 0 hT) (.some (A a+2*B) 0 hU) g) →
      (ContinuousCohomology.map φ (𝟙 _) 1).hom (π _ 1 z)=0 := by
  intro A E φ tr Br vr j chart
  have ny : Y ≠ 0 := by rintro rfl; simp at nm
  have nc : c ≠ 0 := by rintro rfl; simp at nm
  obtain ⟨U,W,S,H,eq,reg,fix⟩ := fixed_affine_tangent_chart_preserving_regular dense
    a b r X Y Z c nr hb nc ny nz hd base u w s h chart
  exact regular_tangent_restriction_zero (V := V) a b r X Y Z c hb hd nm base U W S H t B v
    (reg ns) tr Br vr eq (fun g => ⟨(fix g).1,(fix g).2.1,(fix g).2.2.1⟩)

end DyadicDescent
#print axioms DyadicDescent.local_regular_tangent_restriction_zero

import AlgebraizeTangentChart
import TangentRelativeEmbedding

/-! Local tangent equations over the fixed field of absolute restriction. -/

namespace DyadicDescent

def AffineTangentChart {F : Type*} [Field F] (a b r X Y Z c u w s h : F) : Prop :=
  r*w^2=r^2*u^4-2*a*r*u^2+(a^2-4*b) ∧
  conicPolar b r X Y Z (r*u^2-a) 1 w=c*s^2 ∧
  s*h=Y*(r*u^2-a)-X ∧ 4*b*h^2=2*c*(X*(r*u^2-a)-4*b*Y)-c^2*s^2

private theorem chart_map_iff {F D : Type*} [Field F] [Field D] (f : F →+* D)
    (a b r X Y Z c u w s h : F) :
    AffineTangentChart (f a) (f b) (f r) (f X) (f Y) (f Z) (f c) (f u) (f w) (f s) (f h) ↔
    AffineTangentChart a b r X Y Z c u w s h := by
  unfold AffineTangentChart conicPolar
  simp only [←map_ofNat f, ←map_one f, ←map_pow, ←map_mul, ←map_sub, ←map_add, f.injective.eq_iff]

theorem fixed_affine_tangent_chart_preserving_regular {K V : Type} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : K) (nr : r ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (hd : a^2-4*b ≠ 0) (base : X^2=4*b*Y^2+r*Z^2)
    (u w s h : V) :
    let j := algebraMap K V
    let A := algebraMap K (AlgebraicClosure K)
    AffineTangentChart (j a) (j b) (j r) (j X) (j Y) (j Z) (j c) u w s h →
    ∃ U W S H : AlgebraicClosure K,
      AffineTangentChart (A a) (A b) (A r) (A X) (A Y) (A Z) (A c) U W S H ∧ (s ≠ 0 → S ≠ 0) ∧
      ∀ g : Field.absoluteGaloisGroup V, let σ := (Field.absoluteGaloisGroup.map j g).toAlgHom
        σ U=U ∧ σ W=W ∧ σ S=S ∧ σ H=H := by
  intro j A pt
  obtain ⟨U,W,S,H,p,reg,hU,hW,hS,hH⟩ :=
    algebraize_affine_tangent_chart_preserving_regular dense a b r X Y Z c nr nb nc ny nz hd base u w s h pt
  let L := algebraicClosure K V
  let k := algebraMap K L
  let U' : L := ⟨U,mem_algebraicClosure_iff.mpr hU⟩
  let W' : L := ⟨W,mem_algebraicClosure_iff.mpr hW⟩
  let S' : L := ⟨S,mem_algebraicClosure_iff.mpr hS⟩
  let H' : L := ⟨H,mem_algebraicClosure_iff.mpr hH⟩
  have q := (chart_map_iff L.val.toRingHom (k a) (k b) (k r) (k X) (k Y) (k Z) (k c) U' W' S' H').mp p
  obtain ⟨f,comm,fix⟩ := fixed_relative_closure_embedding (K := K) (V := V)
  refine ⟨f U', f W', f S', f H', ?_,fun ns => (map_ne_zero f).mpr (fun eq => reg ns (congrArg Subtype.val eq)),fun g => ⟨fix g _,fix g _,fix g _,fix g _⟩⟩
  have coeff (x : K) : f (k x) = A x := comm x
  simpa only [coeff] using (chart_map_iff f _ _ _ _ _ _ _ _ _ _ _).mpr q

theorem fixed_affine_tangent_chart {K V : Type} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : K) (nr : r ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (hd : a^2-4*b ≠ 0) (base : X^2=4*b*Y^2+r*Z^2)
    (u w s h : V) :
    let j := algebraMap K V
    let A := algebraMap K (AlgebraicClosure K)
    AffineTangentChart (j a) (j b) (j r) (j X) (j Y) (j Z) (j c) u w s h →
    ∃ U W S H : AlgebraicClosure K,
      AffineTangentChart (A a) (A b) (A r) (A X) (A Y) (A Z) (A c) U W S H ∧
      ∀ g : Field.absoluteGaloisGroup V, let σ := (Field.absoluteGaloisGroup.map j g).toAlgHom
        σ U=U ∧ σ W=W ∧ σ S=S ∧ σ H=H := by
  intro j A pt
  obtain ⟨U,W,S,H,q,_,rest⟩ := fixed_affine_tangent_chart_preserving_regular dense a b r X Y Z c nr nb nc ny nz hd base u w s h pt
  exact ⟨U,W,S,H,q,rest⟩

end DyadicDescent
#print axioms DyadicDescent.fixed_affine_tangent_chart

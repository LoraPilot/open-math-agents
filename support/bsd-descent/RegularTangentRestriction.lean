import RegularChartCoboundary
import TangentIsogenousCocycle

/-! A decomposition-fixed regular chart kills the restricted tangent class. -/

namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber CategoryTheory ContinuousCohomology
open scoped Classical

private theorem map_sign_sum {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M ≃+ N) (i j : Bool) (T U : M) :
    f ((if i then T else 0)+(if j then U else 0)) =
      (if i then f T else 0)+(if j then f U else 0) := by
  cases i <;> cases j <;> simp

theorem regular_tangent_restriction_zero {K V : Type} [Field K] [CharZero K] [Field V] [Algebra K V]
    (a b r X Y Z c : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (nm : 2*b*Y*c ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (u w s h t B v : AlgebraicClosure K) (ns : s ≠ 0) :
    let A := algebraMap K (AlgebraicClosure K)
    let E := descentModel (-2*a) (a^2-4*b)
    let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
    t^2=A r → B^2=A b → v^2=A b*(A X+t*A Z)*A c →
    AffineTangentChart (A a) (A b) (A r) (A X) (A Y) (A Z) (A c) u w s h →
    (∀ g, (φ g).toAlgHom u=u ∧ (φ g).toAlgHom w=w ∧ (φ g).toAlgHom s=s) →
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (hU : (E.baseChange (AlgebraicClosure K)).Nonsingular (A a+2*B) 0)
      (z : cocycles E.galoisRepresentation 1),
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t (A (2*b*Y*c)) B v (.some 0 0 hT) (.some (A a+2*B) 0 hU) g) →
      (ContinuousCohomology.map φ (𝟙 _) 1).hom (π _ 1 z)=0 := by
  intro A E φ tr Br vr chart fixed hT hU z hz
  have eqn : E.baseChange (AlgebraicClosure K) = descentModel (-2*A a) ((A a)^2-4*A b) := by
    ext <;> simp [E,A,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  obtain ⟨x,y,hp,_,_,spec⟩ := regular_chart_coboundary (K := K) (A a) (A b) (A X) (A Y) (A Z)
    (A c) u w s h t B v ((map_ne_zero A).mpr hb)
    (by simpa [A,map_ofNat] using (map_ne_zero A).mpr hd)
    (by simpa [A,map_ofNat] using (map_ne_zero A).mpr nm) ns
    (by simpa [tr,A,map_ofNat] using congrArg A base) Br vr (tr.symm ▸ chart)
  let H : (E.baseChange (AlgebraicClosure K)).Nonsingular x y := eqn.symm ▸ hp
  rw [DescentPrincipal.map_π]
  apply DescentPrincipal.π_eq_zero_of_inhom _ (Point.some x y H)
  intro g
  rw [DescentPrincipal.inhom_cocyclesMap,hz]
  let σ := φ g
  obtain ⟨gu,gw,gs⟩ := fixed g
  change _ = Point.map (W' := E) σ.toAlgHom (.some x y H) - .some x y H
  rw [Point.map_some]
  apply (castPoints eqn).injective
  rw [map_sub,cast_some,cast_some]
  have result := spec σ (eqn ▸ (E.baseChange_nonsingular σ.toAlgHom.injective ..).mpr H) (σ.commutes _) (σ.commutes _) (σ.commutes _) (σ.commutes _)
    (σ.commutes _) (σ.commutes _) gu gw gs (by rw [tr]; exact σ.commutes _)
  convert result.symm using 1
  · unfold tangentGaloisCochain
    simp only [σ,map_mul,map_ofNat]
    refine (map_sign_sum (castPoints eqn) _ _ (.some 0 0 hT) (.some (A a+2*B) 0 hU)).trans ?_
    simp only [cast_some]
  · rfl

end DyadicDescent
#print axioms DyadicDescent.regular_tangent_restriction_zero

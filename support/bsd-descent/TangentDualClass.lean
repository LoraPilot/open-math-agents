import GeneralIsogenySha
import TangentGaloisCochain

namespace DyadicDescent
open WeierstrassCurve.Affine IsogenyFiber CategoryTheory TopRep ContRepresentation ContinuousCohomology
open scoped Classical
/-- The dual kills the label sign and retains exactly the quadratic descent character. -/
theorem tangent_cochain_dual_image {K L A A' : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup A] [AddCommGroup A'] (dual : A →+ A') (T U : A) (P : A')
    (hT : dual T=0) (hU : dual U=P) (t m B v : L) (g : L ≃ₐ[K] L) :
    dual (tangentGaloisCochain t m B v T U g) = if g t=t then 0 else P := by
  classical
  by_cases fixed : g t=t <;>
    simp [tangentGaloisCochain,fixed,apply_ite dual,hT,hU]

/-- Projecting the tangent cochain gives the registered quadratic cohomology class. -/
theorem tangent_dual_class {K : Type} [Field K] [CharZero K] (a b : K)
    (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v : AlgebraicClosure K)
    (T U : (descentModel (-2*a) (a^2-4*b)).galoisRepresentation)
    (P : (descentModel a b).galoisRepresentation)
    (hT : descentDual a b hb hd T=0) (hU : descentDual a b hb hd U=P)
    (z : cocycles (descentModel (-2*a) (a^2-4*b)).galoisRepresentation 1)
    (q : cocycles (descentModel a b).galoisRepresentation 1)
    (hz : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g=
      tangentGaloisCochain t m B v T U g)
    (hq : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ q g=
      if g.toAlgHom t=t then 0 else P) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
      (descentDualRepresentation a b hb hd) 1).hom (π _ 1 z)=π _ 1 q := by
  let f := descentDualRepresentation a b hb hd
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  let w := cocyclesMap i f 1 z
  apply (ConcreteCategory.congr_hom (π_map i f 1) z).trans
  change π _ 1 w=π _ 1 q
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply DescentPrincipal.π_eq_zero_of_inhom _ 0
  intro g
  rw [map_zero,sub_zero]
  have val : DescentPrincipal.inhom _ w g=DescentPrincipal.inhom _ q g := by
    rw [hq]
    apply (IsogenyFiber.inhom_map f z g).trans
    rw [hz]
    exact tangent_cochain_dual_image (descentDual a b hb hd) T U P hT hU t m B v g
  unfold DescentPrincipal.inhom at val ⊢
  rw [map_sub]
  exact sub_eq_zero.mpr val

end DyadicDescent
#print axioms DyadicDescent.tangent_dual_class

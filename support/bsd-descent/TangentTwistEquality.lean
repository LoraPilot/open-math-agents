import TangentFiberTwists

/-! A quartic over the ground field detects equality of two tangent lifts whose twists have the given ratio. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem tangent_twist_eq_iff_quartic {K : Type} [Field K] [CharZero K]
    (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v q : AlgebraicClosure K)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (nq : q ≠ 0) (qr : q^2=algebraMap K _ r)
    (hr : ∀ g : Field.absoluteGaloisGroup K, if decide (g.toAlgHom t ≠ t)
      then v^2*g.toAlgHom (v^2)=B^2*m^2 else g.toAlgHom (v^2)=v^2) :
    let E := descentModel a b
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (U : E.galoisRepresentation) (z w : cocycles E.galoisRepresentation 1),
      let T : E.galoisRepresentation := Point.some 0 0 hT
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t m B v T U g) →
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ w g =
        tangentGaloisCochain t (m*q^2) B (q*v) T U g) →
      (π _ 1 w=π _ 1 z ↔ LocallySolubleQuartic K a b r) := by
  intro E hT U z w T hz hw
  have two : T+T=0 := by
    apply Point.add_self_of_Y_eq
    simp [E,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,negY]
  have values (g : Field.absoluteGaloisGroup K) :
      DescentPrincipal.inhom _ (w-z) g = if g.toAlgHom q=q then 0 else T := by
    have sub : DescentPrincipal.inhom _ (w-z) g =
        DescentPrincipal.inhom _ w g - DescentPrincipal.inhom _ z g := by
      unfold DescentPrincipal.inhom
      rw [map_sub]; rfl
    rw [sub,hw,hz,tangent_cochain_change_twist g t m B v q T U two nm nB nv nq
      (by rw [qr]; exact g.commutes _) (hr g)]
    abel
  have crit := quadratic_class_zero_iff_quartic a b r hb hd q nq qr (w-z) hT values
  rwa [map_sub,sub_eq_zero] at crit

end DyadicDescent
#print axioms DyadicDescent.tangent_twist_eq_iff_quartic

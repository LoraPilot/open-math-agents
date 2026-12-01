import TangentFiberTwists

/-! A quartic over the ground field detects equality of two tangent lifts whose twists have the given ratio. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical

theorem tangent_twist_difference_values {K : Type} [Field K] [CharZero K]
    (a b r : K) (t m B v q : AlgebraicClosure K)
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
      ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ (w-z) g =
        if g.toAlgHom q=q then 0 else T := by
  intro E hT U z w T hz hw
  have two : T+T=0 := by
    apply Point.add_self_of_Y_eq
    simp [E,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,negY]
  intro g
  have sub : DescentPrincipal.inhom _ (w-z) g =
      DescentPrincipal.inhom _ w g - DescentPrincipal.inhom _ z g := by
    unfold DescentPrincipal.inhom
    rw [map_sub]; rfl
  rw [sub,hw,hz,tangent_cochain_change_twist g t m B v q T U two nm nB nv nq
    (by rw [qr]; exact g.commutes _) (hr g)]
  abel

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
  have values := tangent_twist_difference_values a b r t m B v q nm nB nv nq qr hr hT U z w hz hw
  have crit := quadratic_class_zero_iff_quartic a b r hb hd q nq qr (w-z) hT values
  rwa [map_sub,sub_eq_zero] at crit

theorem tangent_twist_mem_sha_iff {K : Type} [Field K] [NumberField K]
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
      π _ 1 z ∈ E.tateShafarevich →
      (π _ 1 w ∈ E.tateShafarevich ↔
        (∀ p : InfinitePlace K, LocallySolubleQuartic p.Completion a b r) ∧
        ∀ p : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (p.adicCompletion K) a b r) := by
  intro E hT U z w T hz hw mem
  have values := tangent_twist_difference_values a b r t m B v q nm nB nv nq qr hr hT U z w hz hw
  have nr : r ≠ 0 := by rintro rfl; exact (pow_ne_zero 2 nq) (by simpa using qr)
  have criterion := quadratic_mem_sha_iff a b r hb hd nr q nq qr (w-z) hT values
  rw [map_sub] at criterion
  constructor
  · intro h
    exact criterion.mp (E.tateShafarevich.sub_mem h mem)
  · intro loc
    have h := E.tateShafarevich.add_mem (criterion.mpr loc) mem
    rwa [sub_add_cancel] at h

end DyadicDescent
#print axioms DyadicDescent.tangent_twist_eq_iff_quartic

#print axioms DyadicDescent.tangent_twist_mem_sha_iff

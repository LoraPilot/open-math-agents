import TangentTwistDifference
import PersistentCorrectionQuartic

/-! Each dual Sha kernel correction to a tangent class is a twist by a locally soluble quartic label. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical

theorem tangent_kernel_correction_twist {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v : AlgebraicClosure K)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (hr : ∀ g : Field.absoluteGaloisGroup K, if decide (g.toAlgHom t ≠ t)
      then v^2*g.toAlgHom (v^2)=B^2*m^2 else g.toAlgHom (v^2)=v^2)
    (D : (descentDualShaHom a b hb hd).ker) :
    let E := descentModel (-2*a) (a^2-4*b)
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (U : E.galoisRepresentation) (z : cocycles E.galoisRepresentation 1),
      let T : E.galoisRepresentation := Point.some 0 0 hT
      T+T=0 → (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t m B v T U g) →
      ∃ (r : K) (q : AlgebraicClosure K) (w : cocycles E.galoisRepresentation 1),
        r ≠ 0 ∧ q^2=algebraMap K _ r ∧
        (∀ p : InfinitePlace K, LocallySolubleQuartic p.Completion (-2*a) (a^2-4*b) r) ∧
        (∀ p : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (p.adicCompletion K) (-2*a) (a^2-4*b) r) ∧
        π _ 1 w=π _ 1 z+D.val.val ∧ ∀ g : Field.absoluteGaloisGroup K,
          DescentPrincipal.inhom _ w g=tangentGaloisCochain t (m*q^2) B (q*v) T U g := by
  intro E hT U z T two hz
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  have kill := (SetLike.ext_iff.mp (dual_sha_kernel_eq_second a b hb hd hd') D.val).mp D.property
  obtain ⟨d,rep,hT',r,q,nr,tr,val⟩ := descent_kernel_quadratic _ _ hd hd' D.val kill
  have nq : q ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  obtain ⟨inf,fin⟩ := (quadratic_mem_sha_iff _ _ r hd hd' nr q nq tr d hT' val).mp
    (rep.symm ▸ D.val.property)
  refine ⟨r,q,z+d,nr,tr,inf,fin,by rw [map_add,rep],?_⟩
  intro g
  have sum : DescentPrincipal.inhom _ (z+d) g =
      DescentPrincipal.inhom _ z g + DescentPrincipal.inhom _ d g := by
    unfold DescentPrincipal.inhom
    rw [map_add]; rfl
  rw [sum,hz,val]
  exact (tangent_cochain_change_twist g t m B v q T U two nm nB nv nq
    (by rw [tr]; exact g.commutes _) (hr g)).symm

end DyadicDescent
#print axioms DyadicDescent.tangent_kernel_correction_twist

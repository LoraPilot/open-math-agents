import DualH1Kernel
import TangentFiberTwists

/-! Every dual preimage of a tangent class is realized by a global twist. -/
namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem tangent_twist_of_dual_preimage {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v : AlgebraicClosure K)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (hr : ∀ g : Field.absoluteGaloisGroup K, if decide (g.toAlgHom t ≠ t)
      then v^2*g.toAlgHom (v^2)=B^2*m^2 else g.toAlgHom (v^2)=v^2)
    :
    let E := descentModel (-2*a) (a^2-4*b)
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (U : E.galoisRepresentation) (z : cocycles E.galoisRepresentation 1),
      let T : E.galoisRepresentation := Point.some 0 0 hT
      ∀ W : continuousCohomology 1 E.galoisRepresentation,
      let dual := (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom
      dual W=dual (π _ 1 z) → T+T=0 → (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t m B v T U g) →
      ∃ (r : K) (q : AlgebraicClosure K) (w : cocycles E.galoisRepresentation 1),
        r ≠ 0 ∧ q^2=algebraMap K _ r ∧
        π _ 1 w=W ∧ ∀ g : Field.absoluteGaloisGroup K,
          DescentPrincipal.inhom _ w g=tangentGaloisCochain t (m*q^2) B (q*v) T U g := by
  intro E hT U z T W dual eq two hz
  have kill : dual (W-π _ 1 z)=0 := by rw [map_sub,eq,sub_self]
  obtain ⟨d,rep,r,q,nr,tr,val⟩ := dual_h1_kernel_quadratic a b hb hd _ hT kill
  have nq : q ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  refine ⟨r,q,z+d,nr,tr,?_,?_⟩
  · rw [map_add,rep]; abel
  · intro g
    have sum : DescentPrincipal.inhom _ (z+d) g =
        DescentPrincipal.inhom _ z g + DescentPrincipal.inhom _ d g := by
      unfold DescentPrincipal.inhom
      rw [map_add]; rfl
    rw [sum,hz,val]
    exact (tangent_cochain_change_twist g t m B v q T U two nm nB nv nq
      (by rw [tr]; exact g.commutes _) (hr g)).symm

end DyadicDescent
#print axioms DyadicDescent.tangent_twist_of_dual_preimage

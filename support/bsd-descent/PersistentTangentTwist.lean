import TangentFiberTwists

/-! A compatible tower selects one tangent twist at every depth. -/
namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical

theorem persistent_tangent_twist {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v : AlgebraicClosure K)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (hr : ∀ g : Field.absoluteGaloisGroup K, if decide (g.toAlgHom t ≠ t)
      then v^2*g.toAlgHom (v^2)=B^2*m^2 else g.toAlgHom (v^2)=v^2)
    (S : ℕ → (descentModel a b).tateShafarevich) (half : ∀ n, 2 • S (n+1)=S n)
    (W : (descentModel (-2*a) (a^2-4*b)).tateShafarevich)
    (lift : descentDualShaHom a b hb hd W=S 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (U : E.galoisRepresentation) (z : cocycles E.galoisRepresentation 1),
      let T : E.galoisRepresentation := Point.some 0 0 hT
      π _ 1 z=W.val → T+T=0 → (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t m B v T U g) →
      ∃ (r : K) (q : AlgebraicClosure K) (w : cocycles E.galoisRepresentation 1),
        r ≠ 0 ∧ q^2=algebraMap K _ r ∧
        (∀ p : InfinitePlace K, LocallySolubleQuartic p.Completion (-2*a) (a^2-4*b) r) ∧
        (∀ p : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (p.adicCompletion K) (-2*a) (a^2-4*b) r) ∧
        (∀ n, π _ 1 w=((2^n : ℕ) • descentShaHom a b hb hd (S (n+1))).val) ∧ ∀ g : Field.absoluteGaloisGroup K,
          DescentPrincipal.inhom _ w g=tangentGaloisCochain t (m*q^2) B (q*v) T U g := by
  intro E hT U z T rep two hz
  obtain ⟨D,levels⟩ := persistent_dual_lift_correction a b hb hd S half W lift
  obtain ⟨r,q,w,nr,tr,inf,fin,eq,values⟩ :=
    tangent_kernel_correction_twist a b hb hd t m B v nm nB nv hr D hT U z two hz
  refine ⟨r,q,w,nr,tr,inf,fin,fun n => ?_,values⟩
  rw [eq,rep,←levels n]
  rfl

end DyadicDescent
#print axioms DyadicDescent.persistent_tangent_twist

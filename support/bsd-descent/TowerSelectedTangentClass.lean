import TangentDualPreimage

/-! A tower selects a nonzero everywhere locally trivial twist of an unrestricted tangent lift. -/
namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem tower_selects_tangent_twist {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t m B v : AlgebraicClosure K)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (hr : ∀ g : Field.absoluteGaloisGroup K, if decide (g.toAlgHom t ≠ t)
      then v^2*g.toAlgHom (v^2)=B^2*m^2 else g.toAlgHom (v^2)=v^2)
    (S : ℕ → (descentModel a b).tateShafarevich) (half : ∀ n, 2 • S (n+1)=S n)
    (nz : S 0 ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    ∀ (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (U : E.galoisRepresentation) (z : cocycles E.galoisRepresentation 1),
      let T : E.galoisRepresentation := Point.some 0 0 hT
      let dual := (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom
      dual (π _ 1 z)=(S 0).val → T+T=0 → (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        tangentGaloisCochain t m B v T U g) →
      ∃ (r : K) (q : AlgebraicClosure K) (w : cocycles E.galoisRepresentation 1),
        r ≠ 0 ∧ q^2=algebraMap K _ r ∧
        π _ 1 w ∈ E.tateShafarevich ∧ π _ 1 w ≠ 0 ∧
        (∀ n, π _ 1 w=((2^n : ℕ) • descentShaHom a b hb hd (S (n+1))).val) ∧ ∀ g : Field.absoluteGaloisGroup K,
          DescentPrincipal.inhom _ w g=tangentGaloisCochain t (m*q^2) B (q*v) T U g := by
  intro E hT U z T dual proj two hz
  let f := descentShaHom a b hb hd
  let W := f (S 1)
  have down : descentDualShaHom a b hb hd W=S 0 :=
    (descent_dual_after_forward a b hb hd _).trans (half 0)
  have image : dual W.val=dual (π _ 1 z) := (congrArg Subtype.val down).trans proj.symm
  obtain ⟨r,q,w,nr,tr,rep,values⟩ :=
    tangent_twist_of_dual_preimage a b hb hd t m B v nm nB nv hr hT U z W.val image two hz
  refine ⟨r,q,w,nr,tr,rep.symm ▸ W.property,?_,?_,values⟩
  · intro zero
    have h : W=0 := Subtype.ext (rep.symm.trans zero)
    exact nz (down.symm.trans (by rw [h,map_zero]))
  · intro n
    have step : S 1=(2^n : ℕ) • S (n+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,mul_smul,half,←ih]
    exact rep.trans (congrArg Subtype.val ((congrArg f step).trans (map_nsmul f _ _)))

end DyadicDescent
#print axioms DyadicDescent.tower_selects_tangent_twist

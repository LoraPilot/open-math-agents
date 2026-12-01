import GeneralIsogenySha

/-! The full dual-isogeny kernel in H¹ has quadratic representatives, before imposing local conditions. -/

namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber CategoryTheory TopRep ContinuousCohomology
open scoped Classical

theorem dual_h1_kernel_quadratic {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    let f := descentDualRepresentation a b hb hd
    ∀ (S : continuousCohomology 1 E.galoisRepresentation)
      (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0),
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)) f 1).hom S=0 →
      ∃ w : cocycles E.galoisRepresentation 1, π _ 1 w=S ∧
        ∃ (r : K) (q : AlgebraicClosure K), r ≠ 0 ∧ q^2=algebraMap K _ r ∧
          ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ w g =
            if g.toAlgHom q=q then 0 else Point.some 0 0 hT := by
  intro E f S hT kill
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation S
  have hz : π _ 1 (cocyclesMap i f 1 z)=0 := by
    apply (ConcreteCategory.congr_hom (π_map i f 1) z).symm.trans
    change (ContinuousCohomology.map i f 1).hom (π _ 1 z)=0
    rwa [rep]
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ hz
  obtain ⟨P,rfl⟩ := descentDual_surjective a b hb hd Q
  obtain ⟨w,hw,adjust⟩ := subtract_principal E z P
  have values (g : Field.absoluteGaloisGroup K) : DescentPrincipal.inhom _ w g=0 ∨
      DescentPrincipal.inhom _ w g=Point.some 0 0 hT := by
    apply (descentDual_kernel a b hb hd _ hT).mp
    have principal := (inhom_map f z g).symm.trans (hQ g)
    have inter := DFunLike.congr_fun (f.hom.isIntertwining' g) P
    change f.hom (DescentPrincipal.inhom _ w g)=0
    erw [adjust,map_sub,map_sub]
    exact sub_eq_zero.mpr (principal.trans (congrArg (· - f.hom P) inter.symm))
  let T : (E.baseChange (AlgebraicClosure K)).Point := .some 0 0 hT
  let f : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) → (E.baseChange (AlgebraicClosure K)).Point :=
    fun σ => DescentPrincipal.inhom _ w σ
  have two : T+T=0 := Point.add_of_Y_eq rfl (by simp [E,descentModel,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,WeierstrassCurve.Affine.negY])
  have mul (g h : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : f (g*h)=f g+f h := by
    have eq := DescentPrincipal.inhom_mul w (g : Field.absoluteGaloisGroup K) h
    change f (g*h) = f g + Point.map (W' := E) g.toAlgHom (f h) at eq
    rw [eq]
    congr 1
    rcases values h with h0|h0
    · change f h=0 at h0; rw [h0,map_zero]
    · change f h=T at h0; rw [h0]; simp [T,Point.map_some]
  have closed : IsClosed {g | f g=0} := by
    have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact isClosed_singleton.preimage (DescentPrincipal.continuous_inhom w)
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  obtain ⟨r,t,hr,ht,h⟩ := QuadraticCharacter.realize T two f mul values closed
  exact ⟨w,hw.trans rep,r,t,hr,ht,h⟩

end DyadicDescent
#print axioms DyadicDescent.dual_h1_kernel_quadratic

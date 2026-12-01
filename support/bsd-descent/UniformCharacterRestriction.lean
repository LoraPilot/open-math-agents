import UniformSplitField

/-! A model-dependent finite restriction kills the selected dual lift of every tower. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology CategoryTheory
open scoped Classical

theorem uniform_selected_lift_restriction {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      ∀ (S : ℕ → (descentModel a (B^2)).tateShafarevich),
        descentShaHom a (B^2) hb hd (S 0)=0 → 2 • S 1=S 0 →
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
          (𝟙 _) 1).hom (descentShaHom a (B^2) hb hd (S 1)).val=0 := by
  have nb : B ≠ 0 := fun h => hb (by simp [h])
  obtain ⟨L,fin,split⟩ := uniform_split_twist_field a B nb hd
  refine ⟨L,fin,fun S kill half => ?_⟩
  obtain ⟨r,d,t,q,nr,nd,tr,qd,_,localPts,⟨_,_,z,rep,hz⟩,_⟩ :=
    tower_has_locally_soluble_split_twist a B hb hd S kill half
  obtain ⟨sr,sd⟩ := split (Units.mk0 r nr) (Units.mk0 d nd) localPts
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K L)
  have fixed (v : K) (s : AlgebraicClosure K) (root : s^2=algebraMap K _ v)
      (sq : IsSquare (algebraMap K L v)) (g : Field.absoluteGaloisGroup L) : (φ g).toAlgHom s=s := by
    obtain ⟨u,hu⟩ := sq
    have eq : (j s)^2=(algebraMap L (AlgebraicClosure L) u)^2 := by
      rw [←map_pow,root,hj,hu,map_mul,pow_two]
    apply j.injective
    rw [show j ((φ g).toAlgHom s)=g.toAlgHom (j s) from comm g s]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> simp [e,g.toAlgHom.commutes]
  rw [←rep,DescentPrincipal.map_π]
  apply DescentPrincipal.π_eq_zero_of_inhom _ 0
  intro g
  rw [DescentPrincipal.inhom_cocyclesMap,hz]
  have ht := fixed r t tr sr g
  have hq := fixed d q qd sd g
  dsimp only [φ] at ht hq
  simp only [if_pos ht,if_pos hq,map_zero,sub_zero]
  exact add_zero _

end DyadicDescent
#print axioms DyadicDescent.uniform_selected_lift_restriction

import TangentQuadraticLift
import DualH1Kernel

/-! Two global squareclasses represent the tower-selected lift on a split model. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology
open scoped Classical

theorem split_tower_character_pair {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : 2 • S 1=S 0) :
    let A := algebraMap K (AlgebraicClosure K)
    let E := descentModel (-2*a) (a^2-4*B^2)
    ∃ (r d : K) (t q : AlgebraicClosure K)
      (hU : (E.baseChange _).Nonsingular (A a+2*A B) 0)
      (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (w : cocycles E.galoisRepresentation 1),
      r ≠ 0 ∧ d ≠ 0 ∧ t^2=A r ∧ q^2=A d ∧ π _ 1 w=(descentShaHom a (B^2) hb hd (S 1)).val ∧
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ w g =
        (if g.toAlgHom t=t then 0 else Point.some _ _ hU) +
        (if g.toAlgHom q=q then 0 else Point.some _ _ hT)) ∧
      ∃ hP p, π _ 1 p=(S 0).val ∧ ∀ g : Field.absoluteGaloisGroup K,
        DescentPrincipal.inhom _ p g=if g.toAlgHom t=t then 0 else Point.some 0 0 hP := by
  intro A E
  obtain ⟨p,rep,hP,r,t,nr,tr,hp⟩ := descent_kernel_quadratic a (B^2) hb hd (S 0) kill
  have nt : t ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  obtain ⟨hT,hU,twoT,twoU,act⟩ := tangent_geometric_sign_generators a (B^2) hb hd
    (A B) (by rw [map_pow])
  let U : E.galoisRepresentation := Point.some _ _ hU
  let f := fun g : Field.absoluteGaloisGroup K => if g.toAlgHom t=t then (0 : E.galoisRepresentation) else U
  obtain ⟨cont,mul⟩ := QuadraticCharacter.of_root r t tr nt U twoU
  let topG : IsTopologicalGroup (Field.absoluteGaloisGroup K) :=
    inferInstanceAs (IsTopologicalGroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))
  obtain ⟨z,hz⟩ := @DescentPrincipal.exists_inhom (Field.absoluteGaloisGroup K) _ _ topG
    E.galoisRepresentation (by infer_instance) f cont (fun g h => by
      have fix : E.galoisRepresentation.ρ g (f h)=f h := by
        dsimp only [f]; split
        · exact map_zero _
        · change Point.map (W' := E) g.toAlgHom (.some _ _ hU) = .some _ _ hU
          rw [Point.map_some]; congr 1 <;> simp [A,map_ofNat]
      rw [fix]; exact mul g h)
  have nx : A a+2*A B ≠ 0 := by
    intro eq
    apply (map_ne_zero A).mpr hd
    simp only [map_sub,map_pow,map_mul,map_ofNat]
    linear_combination (A a-2*A B)*eq
  let dual := (ContinuousCohomology.map (X := E.galoisRepresentation) (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
    (descentDualRepresentation a (B^2) hb hd) 1).hom
  have proj : dual (π _ 1 z)=π _ 1 p := by
    refine tangent_dual_class a (B^2) hb hd t 1 1 1 (.some 0 0 hT) U (.some 0 0 hP) ?_ ?_ z p ?_ hp
    · exact (descentDual_kernel a (B^2) hb hd _ hT).mpr (Or.inr rfl)
    · exact tangent_dual_projection hb hd U hT hP (by dsimp [U]; intro h; cases h)
        (fun h => nx ((Point.some.injEq ..).mp h).1) twoU
    · intro g
      rw [hz]
      change AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K at g
      change (if g t=t then 0 else U)=_
      by_cases e : g t=t <;>
        simp [tangentGaloisCochain,tangentActionSign,radicalMinus,e] <;> norm_num <;> simp
  let W := descentShaHom a (B^2) hb hd (S 1)
  have down : dual W.val=(S 0).val := congrArg Subtype.val
    ((descent_dual_after_forward a (B^2) hb hd (S 1)).trans half)
  have zero : dual (W.val-π _ 1 z)=0 := by rw [map_sub,down,proj,rep,sub_self]
  obtain ⟨v,hv,d,q,nd,hq,val⟩ := dual_h1_kernel_quadratic a (B^2) hb hd _ hT zero
  refine ⟨r,d,t,q,hU,hT,z+v,nr,nd,tr,hq,?_,(fun g => ?_),hP,p,rep,hp⟩
  · rw [map_add,hv]; change _=W.val; abel
  · have eq : DescentPrincipal.inhom _ (z+v) g=DescentPrincipal.inhom _ z g+DescentPrincipal.inhom _ v g := by
      unfold DescentPrincipal.inhom; rw [map_add]; rfl
    rw [eq,hz,val]; rfl

end DyadicDescent
#print axioms DyadicDescent.split_tower_character_pair

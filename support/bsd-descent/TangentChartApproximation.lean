import QuarticApproximation
import QuarticTangents

namespace DyadicDescent
open Filter Set
open scoped Topology

/-- Simultaneously preserve two successive nonzero square roots while
moving the free parameter into the dense ground field. -/
theorem approximate_successive_squares {K V : Type*} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (f : V → V) (g : V × V → V) (x w s : V) (cf : Continuous f) (cg : Continuous g)
    (nw : w ≠ 0) (ns : s ≠ 0) (eqw : f x=w^2) (eqs : g (x,w)=s^2) :
    ∃ X : K, ∃ W S : V, W ≠ 0 ∧ S ≠ 0 ∧ f (algebraMap K V X)=W^2 ∧
      g (algebraMap K V X,W)=S^2 := by
  let sq := fun z : V => z^2
  have openSq (a : V) (na : a ≠ 0) (D : Set V) (near : D ∈ 𝓝 a) :
      sq '' D ∈ 𝓝 (a^2) := by
    rw [← (hasStrictDerivAt_pow 2 a).map_nhds_eq (by simp [na])]
    exact Filter.image_mem_map near
  have window : g ⁻¹' (sq '' ({0}ᶜ : Set V)) ∈ 𝓝 (x,w) := by
    apply cg.continuousAt.preimage_mem_nhds
    rw [eqs]
    exact openSq s ns _ (isClosed_singleton.isOpen_compl.mem_nhds ns)
  rw [nhds_prod_eq] at window
  obtain ⟨A,ha,B,hb,box⟩ := Filter.mem_prod_iff.mp window
  have roots := openSq w nw _ (inter_mem hb (isClosed_singleton.isOpen_compl.mem_nhds nw))
  have param : A ∩ f ⁻¹' (sq '' (B ∩ ({0}ᶜ : Set V))) ∈ 𝓝 x := by
    apply inter_mem ha
    apply cf.continuousAt.preimage_mem_nhds
    rwa [eqw]
  obtain ⟨O,sub,op,atx⟩ := mem_nhds_iff.mp param
  obtain ⟨X,hX⟩ := dense.exists_mem_open op ⟨x,atx⟩
  obtain ⟨inside,W,⟨inB,nW⟩,wEq⟩ := sub hX
  obtain ⟨S,nS,sEq⟩ := box (show (algebraMap K V X,W) ∈ A ×ˢ B from ⟨inside,inB⟩)
  exact ⟨X,W,S,nW,nS,wEq.symm,sEq.symm⟩
/-- Move the free abscissa into the ground field while retaining both local square roots. -/
theorem approximate_tangent_chart {K V : Type*} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r X Y Z c : V) (nr : r ≠ 0) (nc : c ≠ 0) (u w s : V)
    (nw : w ≠ 0) (ns : s ≠ 0)
    (quartic : r*w^2=r^2*u^4-2*a*r*u^2+(a^2-4*b))
    (ev : conicPolar b r X Y Z (r*u^2-a) 1 w=c*s^2) :
    ∃ q : K, ∃ W S : V, W ≠ 0 ∧ S ≠ 0 ∧
      r*W^2=r^2*(algebraMap K V q)^4-2*a*r*(algebraMap K V q)^2+(a^2-4*b) ∧
      conicPolar b r X Y Z (r*(algebraMap K V q)^2-a) 1 W=c*S^2 := by
  let f := fun u : V => (r^2*u^4-2*a*r*u^2+(a^2-4*b))/r
  let g := fun p : V × V => conicPolar b r X Y Z (r*p.1^2-a) 1 p.2/c
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g := by unfold g conicPolar; fun_prop
  obtain ⟨q,W,S,hW,hS,hw,hs⟩ := approximate_successive_squares dense f g u w s cf cg nw ns
    ((div_eq_iff nr).mpr (by linear_combination -quartic))
    ((div_eq_iff nc).mpr (by linear_combination ev))
  exact ⟨q,W,S,hW,hS,by linear_combination -((div_eq_iff nr).mp hw),
    by linear_combination (div_eq_iff nc).mp hs⟩

end DyadicDescent
#print axioms DyadicDescent.approximate_tangent_chart

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace DyadicDescent
open Filter Set
open scoped Topology

/-- At a nonzero local square, both quartic parameters can be chosen in a dense base field. -/
theorem approximate_quartic_square {K V : Type} [Field K] [NontriviallyNormedField V]
    [CompleteSpace V] [CharZero V] [Algebra K V] (dense : DenseRange (algebraMap K V))
    (a b r : K) (hr : r ≠ 0) (u v w : V) (hw : w ≠ 0)
    (H : algebraMap K V r*w^2=(algebraMap K V r)^2*u^4-
      2*algebraMap K V a*algebraMap K V r*u^2*v^2+
      ((algebraMap K V a)^2-4*algebraMap K V b)*v^4) :
    ∃ U W : K, ∃ s : V, s ≠ 0 ∧
      algebraMap K V r*s^2=(algebraMap K V r)^2*(algebraMap K V U)^4-
      2*algebraMap K V a*algebraMap K V r*(algebraMap K V U)^2*(algebraMap K V W)^2+
      ((algebraMap K V a)^2-4*algebraMap K V b)*(algebraMap K V W)^4 := by
  let j := algebraMap K V
  let F := fun p : V × V => ((j r)^2*p.1^4-2*j a*j r*p.1^2*p.2^2+
    ((j a)^2-4*j b)*p.2^4)/j r
  have cont : Continuous F := by unfold F; fun_prop
  have val : F (u,v) = w^2 := (div_eq_iff ((map_ne_zero j).mpr hr)).mpr (by
    simpa [mul_comm] using H.symm)
  have sq := (hasStrictDerivAt_pow 2 w).map_nhds_eq (by simp [hw])
  have mem : (fun x : V => x^2) '' ({0}ᶜ : Set V) ∈ 𝓝 (w^2) := by
    rw [←sq]
    exact Filter.image_mem_map (isClosed_singleton.isOpen_compl.mem_nhds hw)
  obtain ⟨O,hO,op,atw⟩ := mem_nhds_iff.mp mem
  obtain ⟨⟨U,W⟩,hit⟩ := (dense.prodMap dense).exists_mem_open (op.preimage cont)
    ⟨(u,v),by simpa [val] using atw⟩
  obtain ⟨s,hs,eq⟩ := hO hit
  exact ⟨U,W,s,hs,by
    have h := (eq_div_iff ((map_ne_zero j).mpr hr)).mp eq
    simpa [mul_comm] using h⟩

end DyadicDescent
#print axioms DyadicDescent.approximate_quartic_square

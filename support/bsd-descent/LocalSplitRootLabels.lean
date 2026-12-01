import IteratedCharacterWitness

/-! The three labelled torsion points on a base-changed split descent model. -/
namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

theorem base_changed_split_root_labels {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] (a B : K) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (E : Affine K) (model : E=descentModel (-2*a) (a^2-4*B^2)) :
    let A := algebraMap K L
    let j := A (a+2*B)
    let k := A (a-2*B)
    let W := E.baseChange L
    W=descentModel (-(j+k)) (j*k) ∧ 0 ≠ j ∧ 0 ≠ k ∧ j ≠ k ∧
      ∃ (hi : W.Nonsingular 0 0) (hj : W.Nonsingular j 0) (hk : W.Nonsingular k 0),
        Point.some j 0 hj+Point.some 0 0 hi=Point.some k 0 hk ∧
        Point.some 0 0 hi+Point.some 0 0 hi=0 := by
  intro A j k W
  have bc : W=descentModel (-2*A a) ((A a)^2-4*(A B)^2) := by
    subst E
    ext <;> simp [W,A,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  have jp : j=A a+2*A B := by simp [j,map_ofNat]
  have km : k=A a-2*A B := by simp [k,map_ofNat]
  have disc : (A a)^2-4*(A B)^2 ≠ 0 := by simpa [map_ofNat] using (map_ne_zero A).mpr hd
  have prod : j*k ≠ 0 := by rw [jp,km]; convert disc using 1; ring
  refine ⟨?_,(left_ne_zero_of_mul prod).symm,(right_ne_zero_of_mul prod).symm,?_,?_⟩
  · rw [bc,jp,km]
    congr 1 <;> ring
  · intro h
    apply (map_ne_zero A).mpr nb
    rw [jp,km] at h
    linear_combination h/4
  · rw [bc,jp,km]
    obtain ⟨hi,hj,hk,two,_,sum⟩ := tangent_twotorsion_roots (A a) ((A B)^2) (A B)
      (pow_ne_zero _ ((map_ne_zero A).mpr nb)) disc rfl
    exact ⟨hi,hj,hk,sum,two⟩

end DyadicDescent
#print axioms DyadicDescent.base_changed_split_root_labels

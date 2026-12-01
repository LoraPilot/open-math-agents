import TangentAffineWitness

namespace DyadicDescent

/-- A square root of either chart factor yields the nonsingular affine witness. -/
theorem affine_witness_of_chart_factor {F : Type*} [Field F] [CharZero F]
    (a b B p k v : F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hB : B^2=b)
    (chart : (p^2-a)^2=4*b+v^2) (root : 2*k^2=p^2-a+v) :
    let X := 2*k^2+a+2*p*k
    k ≠ 0 ∧ p^2=k^2+a+(B/k)^2 ∧ X ≠ 0 ∧
      (descentModel (-2*a) (a^2-4*b)).Nonsingular X (2*k*X) := by
  have factor : k^2*(p^2-a-k^2)=b := by
    linear_combination (chart + (p^2-a+v-2*k^2-2*v)*root)/4
  have nk : k ≠ 0 := by
    intro h
    exact hb (by simpa [h] using factor.symm)
  have rel : p^2=k^2+a+(B/k)^2 := by
    field_simp
    linear_combination factor - hB
  have prod : (k*(B/k))^2=b := by
    rw [mul_comm k (B/k), div_mul_cancel₀ B nk, hB]
  exact ⟨nk,rel,local_affine_witness_smooth a b p k (B/k) hb hd prod rel⟩

end DyadicDescent
#print axioms DyadicDescent.affine_witness_of_chart_factor

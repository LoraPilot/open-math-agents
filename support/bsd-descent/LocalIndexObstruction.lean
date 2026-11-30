import LocalDecomposition

/-! Rational dyadic torsion forces the local splitting cutoff to grow. -/

namespace DyadicDescent

/-- A torsion-free local chart must pay for every rational torsion point
in its finite index. Thus at a prime where a point of order 2^m becomes
rational, the valuation in the finite cutoff is already at least m. -/
theorem local_index_of_rational_torsion {B : Type*} [AddCommGroup B]
    (U : AddSubgroup B) [U.FiniteIndex] [IsAddTorsionFree U]
    (P : B) (m : ℕ) (ord : addOrderOf P=2^m) : m ≤ U.index.factorization 2 := by
  have tor : (2^m : ℕ) • P=0 := ord ▸ addOrderOf_nsmul_eq_zero P
  let R : U := ⟨U.index • P,U.nsmul_index_mem P⟩
  have h : (2^m : ℕ) • R=0 := by
    apply Subtype.ext
    change (2^m : ℕ) • (U.index • P)=0
    rw [smul_comm,tor,smul_zero]
  have rzero : R=0 := (nsmul_right_injective (by positivity : (2:ℕ)^m ≠ 0)) (h.trans (nsmul_zero _).symm)
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show U.index • P=0 from congrArg Subtype.val rzero)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization
    (AddSubgroup.FiniteIndex.index_ne_zero (H := U))).mp (ord ▸ dvd)

end DyadicDescent
#print axioms DyadicDescent.local_index_of_rational_torsion

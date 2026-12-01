import SelmerProjection
import Mathlib.FieldTheory.Galois.Infinite

namespace DyadicDescent
open WeierstrassCurve

private theorem galoisClosure (K : Type) [Field K] [CharZero K] :
    IsGalois K (AlgebraicClosure K) := IsGalois.mk

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero dyadic Sha class stays nonprincipal on the fixing subgroup
of any odd-degree intermediate field of the algebraic closure. -/
theorem nonprincipal_over_odd_field (E : Affine ℚ) (c : selmerCocycles E)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    (odd : ¬ 2 ∣ Module.finrank ℚ L) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0) (nz : cocycleProjection E c ≠ 0) :
    ¬ ∃ Q : E.galoisRepresentation, ∀ g ∈ L.fixingSubgroup,
      c.val g = E.galoisRepresentation.ρ g Q-Q := by
  rintro ⟨Q,hQ⟩
  letI : IsGalois ℚ (AlgebraicClosure ℚ) := galoisClosure ℚ
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := L.fixingSubgroup
  have degree : Module.finrank ℚ L = H.index := IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ) L
  have oddIndex : ¬ 2 ∣ H.index := degree ▸ odd
  letI : Finite (Field.absoluteGaloisGroup ℚ ⧸ H) :=
    Nat.finite_of_card_ne_zero (fun h => oddIndex (by
      change H.index = 0 at h
      rw [h]
      exact dvd_zero 2))
  have kill := index_kills_principal_restriction E c H Q hQ
  have divides := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
  rw [(Nat.prime_two.coprime_pow_of_not_dvd (m := n) oddIndex).gcd_eq_one] at divides
  exact nz (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp divides)

end DyadicDescent
#print axioms DyadicDescent.nonprincipal_over_odd_field

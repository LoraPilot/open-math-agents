import ConductorSevenOrderSaturation
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

/-! The Minkowski bound for the conductor-seven cubic field gives class number one. -/
namespace DyadicDescent
open NumberField Module

theorem seven_cubic_class_number {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2) :
    classNumber L = 1 := by
  classical
  let e := (integralBasis L).indexEquiv B.basis
  let b := (integralBasis L).reindex e
  let M := b.toMatrix B.basis
  have intM (i j) : IsIntegral ℤ (M i j) := by
    change IsIntegral ℤ (b.repr (B.basis j) i)
    rw [B.basis_eq_pow,gen]
    let y : 𝓞 L := (T-2)^(j:ℕ)
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 L) L y) i)
    simp [b,NumberField.integralBasis_repr_apply]
    exact isIntegral_intCast _
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det intM)
  have disc : Algebra.discr ℚ B.basis = M.det ^ 2 * Algebra.discr ℚ b := by
    conv_lhs => rw [← b.toMatrix_map_vecMul B.basis]
    exact Algebra.discr_of_matrix_vecMul b M
  have fielddisc : Algebra.discr ℚ b = (discr L : ℚ) := by
    rw [NumberField.coe_discr]
    dsimp only [b]
    rw [Basis.coe_reindex,Algebra.discr_reindex]
  have D := seven_power_basis_abs_discr B T root gen
  rw [disc,fielddisc,← hk,abs_mul,abs_pow] at D
  change |(k:ℚ)|^2 * |(discr L : ℚ)| = 49 at D
  have H : |k|^2 * |discr L| = 49 := by exact_mod_cast D
  have dvd : |discr L| ∣ (49:ℤ) := H ▸ dvd_mul_left _ _
  have small := Int.le_of_dvd (by decide : (0:ℤ)<49) dvd
  apply (classNumber_eq_one_iff.mpr ?_)
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have c := InfinitePlace.card_add_two_mul_card_eq_rank L
  have hc : InfinitePlace.nrComplexPlaces L ≤ 1 := by omega
  have hs : (↑|discr L| : ℝ) ≤ 49 := by exact_mod_cast small
  apply lt_of_le_of_lt hs
  rw [degree]
  interval_cases InfinitePlace.nrComplexPlaces L <;> norm_num [Nat.factorial] <;>
    nlinarith [Real.pi_gt_d2, sq_nonneg (Real.pi-3.14)]

end DyadicDescent
#print axioms DyadicDescent.seven_cubic_class_number

import TowerSplitting
import SelmerTwoQuotient

namespace TowerSplitting

/-- At each depth, a tower forces a full dyadic factor beyond the Kummer
kernel in the size of any finite Selmer group covering that level. -/
theorem selmer_size_divisibility {A S : Type*} [AddCommGroup A] [AddCommGroup S]
    [Finite S] (x : ℕ → A) (nz : x 0 ≠ 0) (two : 2 • x 0 = 0)
    (half : ∀ i, 2 • x (i+1) = x i) (n : ℕ) (f : S →+ A) (lift : x n ∈ f.range) :
    Nat.card f.ker * 2^(n+1) ∣ Nat.card S := by
  let y : f.range := ⟨x n,lift⟩
  have kill := congrArg Subtype.val (card_nsmul_eq_zero' (x := y))
  have divides : addOrderOf (x n) ∣ Nat.card f.range :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  rw [level_order x nz two half] at divides
  rw [← f.ker.card_mul_index,AddSubgroup.index_ker]
  exact Nat.mul_dvd_mul_left _ divides

end TowerSplitting
#print axioms TowerSplitting.selmer_size_divisibility

namespace DyadicDescent
variable {K : Type} [Field K] [NumberField K]
open WeierstrassCurve

theorem rational_tower_selmer_index (E : Affine K) [E.IsElliptic]
    (x : ℕ → E.tateShafarevich) (nz : x 0 ≠ 0) (two : 2 • x 0 = 0)
    (half : ∀ i, 2 • x (i+1) = x i) (n : ℕ) [Finite (SelmerAt E (2^(n+1)))] :
    Nat.card (selmerAtToSha E (2^(n+1))).ker * 2^(n+1) ∣ Nat.card (SelmerAt E (2^(n+1))) := by
  apply TowerSplitting.selmer_size_divisibility x nz two half
  apply (selmer_dyadic_image E _ _).mpr
  rw [← TowerSplitting.level_order x nz two half n]
  exact addOrderOf_nsmul_eq_zero _

end DyadicDescent
#print axioms DyadicDescent.rational_tower_selmer_index

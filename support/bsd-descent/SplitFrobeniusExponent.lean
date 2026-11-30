import FrobeniusKummer
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card

/-! At a split torsion level, the common annihilator of Frobenius Kummer
values modulo torsion coboundaries is exactly a multiple of the level. -/

namespace DyadicDescent

theorem split_frobenius_exponent {M : Type*} [AddCommGroup M] (F : M →+ M)
    (lang : Function.Surjective (fun Q => F Q - Q)) (N D : ℕ)
    (b : ZMod N →+ M) (inj : Function.Injective b)
    (fixed : ∀ U : M, N • U = 0 → F U = U) :
    (∀ Q : M, F (N • Q) = N • Q →
      ∃ U : M, N • U = 0 ∧ D • (F Q - Q) = F U - U) ↔ N ∣ D := by
  constructor
  · intro kill
    have tors : N • b 1 = 0 := by simp [← map_nsmul, nsmul_eq_mul]
    obtain ⟨Q, rational, val⟩ := (frobenius_kummer_values F lang N (b 1)).mp tors
    obtain ⟨U, hU, eq⟩ := kill Q rational
    rw [val, fixed U hU, sub_self, ← map_nsmul, ← b.map_zero] at eq
    exact (ZMod.natCast_eq_zero_iff D N).mp (by simpa [nsmul_eq_mul] using inj eq)
  · rintro ⟨k,rfl⟩ Q rational
    refine ⟨0, by simp, ?_⟩
    have tors : N • (F Q - Q) = 0 := by rw [nsmul_sub, ← map_nsmul, rational, sub_self]
    simp [Nat.mul_comm N k, mul_smul, tors]

theorem split_frobenius_card {M : Type*} [AddCommGroup M] (F : M →+ M)
    (N : ℕ) [NeZero N] (b : ZMod N × ZMod N →+ M) (inj : Function.Injective b)
    (fixed : ∀ p, F (b p) = b p) :
    N^2 ∣ Nat.card {P : M // F P = P} := by
  let H := F.eqLocus (AddMonoidHom.id M)
  let f : ZMod N × ZMod N →+ H := b.codRestrict H fixed
  have h := AddSubgroup.card_dvd_of_injective f
    (fun _ _ eq => inj (congrArg Subtype.val eq))
  change Nat.card (ZMod N × ZMod N) ∣ Nat.card {P : M // F P = P} at h
  simpa [Nat.card_prod, Nat.card_eq_fintype_card, pow_two] using h

end DyadicDescent
#print axioms DyadicDescent.split_frobenius_exponent

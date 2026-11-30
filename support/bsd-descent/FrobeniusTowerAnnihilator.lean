import FrobeniusKummerTower
import Mathlib.GroupTheory.OrderOfElement

/-! The cardinality of the Frobenius-fixed group kills a compatible dyadic tower
modulo a single compatible system of torsion coboundaries. -/

namespace DyadicDescent

theorem frobenius_tower_annihilator {M : Type*} [AddCommGroup M] (F : M →+ M)
    (lang : Function.Surjective (fun Q => F Q - Q)) [Finite {P : M // F P = P}]
    (T : ℕ → M) (base : T 0 = 0)
    (compat : ∀ i j, i ≤ j → (2^(j-i) : ℕ) • T j = T i) :
    let D := Nat.card {P : M // F P = P}
    ∃ U : ℕ → M, (∀ n, (2^n : ℕ) • U n = 0) ∧
      (∀ n, D • T n = F (U n) - U n) ∧
      ∀ i j, i ≤ j → (2^(j-i) : ℕ) • U j = U i := by
  let D := Nat.card {P : M // F P = P}
  obtain ⟨Q, fixed, value, divs⟩ := frobenius_kummer_tower F lang T base compat
  let H := F.eqLocus (AddMonoidHom.id M)
  let P : H := ⟨Q 0, fixed⟩
  have killed : D • Q 0 = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := P))
  refine ⟨fun n => D • Q n, ?_, ?_, ?_⟩
  · intro n
    have h := divs 0 n (Nat.zero_le _)
    rw [Nat.sub_zero] at h
    rw [smul_comm, h, killed]
  · intro n
    rw [← value, nsmul_sub, map_nsmul]
  · intro i j h
    rw [smul_comm, divs i j h]

end DyadicDescent
#print axioms DyadicDescent.frobenius_tower_annihilator

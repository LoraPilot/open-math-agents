import FrobeniusKummer
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.NatInt
import Mathlib.Order.KonigLemma

/-! A compatible tower of Frobenius values admits simultaneous divisions of one
fixed point when the Lang map is surjective and Frobenius has finite fixed group. -/

namespace DyadicDescent

theorem frobenius_kummer_tower {M : Type*} [AddCommGroup M] (F : M →+ M)
    (lang : Function.Surjective (fun Q => F Q - Q)) [Finite {P : M // F P = P}]
    (T : ℕ → M) (base : T 0 = 0)
    (compat : ∀ i j, i ≤ j → (2^(j-i) : ℕ) • T j = T i) :
    ∃ Q : ℕ → M, F (Q 0) = Q 0 ∧ (∀ n, F (Q n) - Q n = T n) ∧
      ∀ i j, i ≤ j → (2^(j-i) : ℕ) • Q j = Q i := by
  let A (n : ℕ) := {P : M // F P - P = T n}
  have (n : ℕ) : Nonempty (A n) := by obtain ⟨P,h⟩ := lang (T n); exact ⟨P,h⟩
  have (n : ℕ) : Finite (A n) := by
    let q := Classical.choice (inferInstance : Nonempty (A n))
    let f (p : A n) : {P : M // F P = P} := ⟨p.val-q.val, by
      rw [map_sub]; have h := p.property.trans q.property.symm; rw [← sub_add_cancel (F p.val) p.val, h]; abel⟩
    exact Finite.of_injective f (fun p r h => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
  let proj {i j : ℕ} (h : i ≤ j) (p : A j) : A i :=
    ⟨(2^(j-i) : ℕ) • p.val, by rw [map_nsmul, ← nsmul_sub, p.property, compat i j h]⟩
  obtain ⟨q,hq⟩ := exists_seq_forall_proj_of_forall_finite (α := A) proj
    (by intro i p; apply Subtype.ext; simp [proj])
    (by intro i j k hij hjk p; apply Subtype.ext
        change _ • (_ • p.val) = _ • p.val
        rw [smul_smul, ← pow_add, show j-i+(k-j)=k-i by omega])
    (fun _ _ => Set.toFinite _)
  exact ⟨fun n => (q n).val, sub_eq_zero.mp ((q 0).property.trans base),
    fun n => (q n).property, fun _ _ h => congrArg Subtype.val (hq h)⟩

end DyadicDescent
#print axioms DyadicDescent.frobenius_kummer_tower

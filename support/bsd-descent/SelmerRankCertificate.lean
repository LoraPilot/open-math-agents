import UniversalTwoTest

/-! A finite Selmer size bound together with enough distinct rational Kummer
classes gives the registered dyadic layer cardinalities. For congruent-number
curves compare Tian, arXiv:1210.8231, Lemma 5.3 and the proof of Theorem 1.3. -/

namespace DyadicDescent
open WeierstrassCurve

theorem sha_layers_of_selmer_count (E : Affine ℚ) {S : Type*} [Finite S] (b : ℕ)
    (size : Nat.card S ≤ b) (rational : Fin b ↪ S)
    (toSha : S → E.tateShafarevich) (zero : ∀ i, toSha (rational i) = 0)
    (covers : ∀ x : E.tateShafarevich, 2 • x = 0 → ∃ s, toSha s = x) (n : ℕ) :
    Nat.card (DyadicLayer E n) = 1 := by
  classical
  have onto : Function.Surjective rational := by
    letI := Fintype.ofFinite S
    apply (Fintype.bijective_iff_injective_and_card rational).mpr
      ⟨rational.injective, le_antisymm (Fintype.card_le_of_injective _ rational.injective)
        (by simpa [Nat.card_eq_fintype_card] using size)⟩ |>.surjective
  have two (x : E.tateShafarevich) (hx : 2 • x = 0) : x = 0 := by
    obtain ⟨s,rfl⟩ := covers x hx
    obtain ⟨i,rfl⟩ := onto s
    exact zero i
  have trivial (x : E.tateShafarevich) (hx : (2^n : ℕ) • x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ, mul_smul] at hx
      exact two x (ih _ hx)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((trivial x x.property).trans (trivial y y.property).symm)⟩,
      ⟨0⟩⟩

end DyadicDescent
#print axioms DyadicDescent.sha_layers_of_selmer_count

import CubicTowerGrowth

namespace DyadicDescent

/-- A trace-zero tower puts a square of residues in the radical tested by
dyadic witnesses, even if the pairing has an infinite target. -/
theorem cubic_tower_pairing_radical {A C M : Type*} [AddCommGroup A] [AddCommGroup C]
    [AddCommGroup M] (σ : A →+ A) (period : ∀ x, σ (σ (σ x)) = x)
    (pair : A →+ C →+ M) (S : ℕ → A) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, 2 • S (i+1) = S i) (tr : S 0 + σ (S 0) + σ (σ (S 0)) = 0)
    (i : ℕ) : let d := 2^(i+1)
    Nonempty ((Fin d × Fin d) ↪ {x : A // d • x = 0 ∧
      ∀ (k : ℕ) (y : C), (2^k : ℕ) • y = 0 → pair x y = 0}) := by
  intro d
  obtain ⟨e⟩ := cubic_tower_deep_embedding σ period S nz two step tr i
  refine ⟨e.trans ⟨fun x => ⟨x.val,x.property.1,fun k y kill => ?_⟩,?_⟩⟩
  · obtain ⟨z,hz⟩ := x.property.2 k
    rw [←hz,map_nsmul,AddMonoidHom.nsmul_apply,←map_nsmul,kill,map_zero]
  · intro x y h
    exact Subtype.ext (congrArg (fun z : {x : A // d • x = 0 ∧
      ∀ (k : ℕ) (y : C), (2^k : ℕ) • y = 0 → pair x y = 0} => z.val) h)

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_pairing_radical

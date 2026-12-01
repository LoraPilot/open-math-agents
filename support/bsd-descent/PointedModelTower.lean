import DivisionModelTower

/-! Transport the tower on the given field of definition of a two-torsion point. -/
namespace DyadicDescent
open WeierstrassCurve Polynomial

theorem pointed_model_tower {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (P : E.Point) (nonzero : P ≠ 0) (two : 2 • P = 0)
    (S : ℕ → E.tateShafarevich) (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0)
    (half : ∀ n, 2 • S (n+1) = S n) :
    ∃ (C : VariableChange K) (a b : K), C • E = descentModel a b ∧
      b ≠ 0 ∧ a^2-4*b ≠ 0 ∧ ∃ T : ℕ → (descentModel a b).tateShafarevich,
        T 0 ≠ 0 ∧ 2 • T 0 = 0 ∧ ∀ n, 2 • T (n+1) = T n := by
  classical
  obtain ⟨r,root⟩ : ∃ r : K, aeval r E.Ψ₂Sq = 0 := by
    cases P with
    | zero => exact False.elim (nonzero rfl)
    | some x y h =>
      rw [two_nsmul] at two
      have eq := eq_neg_of_add_eq_zero_left two
      have hy := ((Affine.Point.some.injEq ..).mp eq).2
      change y = -y - E.a₁*x - E.a₃ at hy
      have he := (E.equation_iff x y).mp h.1
      refine ⟨x,?_⟩
      simp [WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      linear_combination -4 * he + (2*y + E.a₁*x + E.a₃) * hy
  obtain ⟨hb,hd⟩ := division_root_model_nondegenerate E r root
  let C : VariableChange K := ⟨1,r,-E.a₁/2,-(E.a₁*r+E.a₃)/2⟩
  have model := division_root_variable_change E r root
  refine ⟨C,_,_,model,hb,hd,?_⟩
  rw [←model]
  obtain ⟨f,hf⟩ := BSDRootTransport.sha_embedding_of_variable_change E C
  exact ⟨fun n => f (S n),fun h => nz (hf (h.trans (map_zero f).symm)),
    (map_nsmul f _ _).symm.trans ((congrArg f bot).trans (map_zero f)),
    fun n => (map_nsmul f _ _).symm.trans (congrArg f (half n))⟩

end DyadicDescent
#print axioms DyadicDescent.pointed_model_tower

import ZeroJCubicRationalModel
import QuarticShaMembership

/-! A tower on a short Mordell curve over its two-torsion field forces a
persistent quartic on one of two explicitly specified rational models. -/
namespace DyadicDescent
open WeierstrassCurve

theorem mordell_tower_quartics (L : Type) [Field L] [NumberField L] (b : ℚ) (nb : b ≠ 0) :
    let E : Affine ℚ := ⟨0,0,0,0,b⟩
    ∀ [_inst : (E.baseChange L).IsElliptic] [DecidableEq L],
      ∀ P : (E.baseChange L).Point, P ≠ 0 → 2 • P = 0 →
      ∀ S : ℕ → (E.baseChange L).tateShafarevich, S 0 ≠ 0 → 2 • S 0 = 0 →
      (∀ i, 2 • S (i+1) = S i) →
      ∃ (a B : L), ((a = -3*(b:L) ∧ B = 3*(b:L)^2) ∨ (a = 6*(b:L) ∧ B = -3*(b:L)^2)) ∧
        ∃ T : ℕ → (descentModel a B).tateShafarevich, T 0 ≠ 0 ∧
          (∀ i, 2 • T (i+1) = T i) ∧ PersistentQuartic a B T := by
  intro E inst dec P np two S nz bottom half
  have tower := mordell_tower_on_rational_model L b nb P np two S nz bottom half
  let a := -3*(b:L)
  let B := 3*(b:L)^2
  have model : (descentModel (-3*b) (3*b^2)).baseChange L = descentModel a B := by
    ext <;> simp [a,B,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  rw [model] at tower
  obtain ⟨T,nt,bot,step⟩ := tower
  have n : (b:L) ≠ 0 := by exact_mod_cast nb
  have nB : B ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ n)
  have disc : a^2-4*B = -3*(b:L)^2 := by dsimp [a,B]; ring
  have nd : a^2-4*B ≠ 0 := disc ▸ mul_ne_zero (by norm_num) (pow_ne_zero _ n)
  let f := descentShaHom a B nB nd
  by_cases h : f (T 0) = 0
  · exact ⟨a,B,Or.inl ⟨rfl,rfl⟩,T,nt,step,quartic_of_kernel_tower a B nB nd T nt h step⟩
  · rcases persistent_quartic_of_tower a B nB nd T nt bot step with first | second
    · exact ⟨a,B,Or.inl ⟨rfl,rfl⟩,T,nt,step,first⟩
    · refine ⟨-2*a,a^2-4*B,Or.inr ⟨by dsimp [a]; ring,disc⟩,fun i => f (T i),h,?_,second⟩
      intro i; rw [←map_nsmul,step]

end DyadicDescent
#print axioms DyadicDescent.mordell_tower_quartics

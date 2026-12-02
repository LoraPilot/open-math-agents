import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-! A quadratic extension supplies a nonzero twist parameter and a signed square root. -/
namespace DyadicDescent

theorem quadratic_twist_parameter {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (degree : Module.finrank F L = 2) :
    ∃ (σ : L ≃ₐ[F] L) (d : F) (v : Lˣ), σ ≠ 1 ∧ d ≠ 0 ∧
      (v : L)^2 = algebraMap F L d ∧ σ (v : L) = -(v : L) := by
  classical
  have card := (IsGalois.card_aut_eq_finrank F L).trans degree
  obtain ⟨σ,nonid,unique⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[F] L)).mp card
  obtain ⟨x,hx⟩ : ∃ x : L, σ x ≠ x := by
    by_contra! h
    exact nonid (AlgEquiv.ext h)
  let v := Units.mk0 (σ x - x) (sub_ne_zero.mpr hx)
  have square : σ^2 = 1 := card ▸ pow_card_eq_one' (x := σ)
  have period : σ (σ x) = x := congrArg (fun f : L ≃ₐ[F] L => f x) square
  have sign : σ (v : L) = -(v : L) := by
    change σ (σ x - x) = -(σ x - x)
    rw [map_sub,period,neg_sub]
  have fixed : ∀ τ : L ≃ₐ[F] L, τ ((v : L)^2) = (v : L)^2 := by
    intro τ
    by_cases h : τ = 1
    · simp [h]
    · rw [unique τ h,map_pow,sign,neg_sq]
  obtain ⟨d,hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨σ,d,v,nonid,?_,hd.symm,sign⟩
  rintro rfl
  exact (pow_ne_zero 2 v.ne_zero) (hd.symm.trans (map_zero _))

end DyadicDescent
#print axioms DyadicDescent.quadratic_twist_parameter

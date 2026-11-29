import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic
namespace SquareclassSupport

theorem val_of_norm {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) : a.valuation = b.valuation := by
  have base : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb] at h
  exact neg_injective ((zpow_right_strictMono₀ base).injective h)

theorem unit_coefficient {p : ℕ} [Fact p.Prime] (b d u v w : ℚ_[p])
    (hb : b ≠ 0) (vb : b.valuation = 0) (hd : d ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0)
    (he : d*w^2 = d^2*u^4 + b*v^4) : Even d.valuation := by
  by_contra hn
  obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp hn
  let L := d*w^2
  let A := d^2*u^4
  let B := b*v^4
  have lhs (h : L ≠ 0) : L.valuation = 2*k+1+2*w.valuation := by
    have hw : w ≠ 0 := fun hz => h (by simp [L,hz])
    simp [L,Padic.valuation_mul hd (pow_ne_zero _ hw),hk]
  have first (h : A ≠ 0) : A.valuation = 2*(2*k+1)+4*u.valuation := by
    have hu : u ≠ 0 := fun hz => h (by simp [A,hz])
    simp [A,Padic.valuation_mul (pow_ne_zero _ hd) (pow_ne_zero _ hu),hk]
  have second (h : B ≠ 0) : B.valuation = 4*v.valuation := by
    have hv : v ≠ 0 := fun hz => h (by simp [B,hz])
    simp [B,Padic.valuation_mul hb (pow_ne_zero _ hv),vb]
  have non : A ≠ 0 ∨ B ≠ 0 := huv.imp
    (fun h => mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ h))
    (fun h => mul_ne_zero hb (pow_ne_zero _ h))
  have ab : ‖A‖ ≠ ‖B‖ := by
    intro h
    have az : A ≠ 0 := by intro z; rw [z,norm_zero] at h; exact (non.resolve_left (by simp [z])) (norm_eq_zero.mp h.symm)
    have bz : B ≠ 0 := by intro z; simp [z] at h; tauto
    have V := val_of_norm az bz h
    rw [first az, second bz] at V
    omega
  have M : ‖L‖ = max ‖A‖ ‖B‖ := (congrArg norm he).trans (Padic.add_eq_max_of_ne ab)
  have nz : L ≠ 0 := by
    intro z
    rw [z,norm_zero] at M
    rcases non with h|h
    · linarith [le_max_left ‖A‖ ‖B‖,norm_pos_iff.mpr h]
    · linarith [le_max_right ‖A‖ ‖B‖,norm_pos_iff.mpr h]
  rcases le_total ‖B‖ ‖A‖ with h|h
  · rw [max_eq_left h] at M
    have az : A ≠ 0 := fun z => nz (norm_eq_zero.mp (by simpa [z] using M))
    have V := val_of_norm nz az M
    rw [lhs nz,first az] at V
    omega
  · rw [max_eq_right h] at M
    have bz : B ≠ 0 := fun z => nz (norm_eq_zero.mp (by simpa [z] using M))
    have V := val_of_norm nz bz M
    rw [lhs nz,second bz] at V
    omega
end SquareclassSupport
#print axioms SquareclassSupport.unit_coefficient

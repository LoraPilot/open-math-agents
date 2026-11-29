import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace PrimeTwist

theorem valuation_unit {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : IsUnit a) :
    a.valuation = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have h := PadicInt.valuation_mul u.ne_zero u⁻¹.ne_zero
  simp only [Units.mul_inv, PadicInt.valuation_one] at h
  omega

theorem norm_form {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (a b : ℚ_[p])
    (hn : a ≠ 0 ∨ b ≠ 0) :
    a^2 + b^2 ≠ 0 ∧ Even (a^2 + b^2).valuation := by
  suffices aux : ∀ x y : ℚ_[p], x ≠ 0 → ‖y‖ ≤ ‖x‖ →
      x^2 + y^2 ≠ 0 ∧ Even (x^2 + y^2).valuation by
    rcases le_total ‖b‖ ‖a‖ with h | h
    · apply aux a b _ h; intro z; simp [z] at h; tauto
    · rw [add_comm]; apply aux b a _ h; intro z; simp [z] at h; tauto
  intro x y hx hl
  let t : ℤ_[p] := ⟨y/x, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hx)).mpr hl⟩
  let s := 1 + t^2
  have hs : IsUnit s := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    intro he
    have hh : (PadicInt.toZMod t)^2 = -1 := by
      simpa [s, eq_neg_iff_add_eq_zero, add_comm] using he
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hh hp
  have ns : (s : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hs.ne_zero
  have he : x^2 + y^2 = x^2 * (s : ℚ_[p]) := by
    change x^2 + y^2 = x^2 * (1 + (y/x)^2)
    field_simp [hx]
  rw [he]
  refine ⟨mul_ne_zero (pow_ne_zero _ hx) ns, ?_⟩
  rw [Padic.valuation_mul (pow_ne_zero _ hx) ns, Padic.valuation_pow,
    PadicInt.valuation_coe, valuation_unit hs]
  exact ⟨x.valuation, by simp; ring⟩

theorem dual_odd_valuation {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (d u v w : ℚ_[p]) (hd : d ≠ 0) (ho : Odd d.valuation)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    d * w^2 ≠ d^2 * u^4 + 4 * (p : ℚ_[p])^2 * v^4 := by
  intro he
  have pp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have nh : d * u^2 ≠ 0 ∨ 2 * (p : ℚ_[p]) * v^2 ≠ 0 := by
    rcases huv with hu | hv
    · exact Or.inl (mul_ne_zero hd (pow_ne_zero _ hu))
    · exact Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) pp) (pow_ne_zero _ hv))
  obtain ⟨hn, ⟨j,hj⟩⟩ := norm_form hp _ _ nh
  have h : d * w^2 = (d*u^2)^2 + (2*(p : ℚ_[p])*v^2)^2 := by linear_combination he
  have hw : w ≠ 0 := fun hz => hn (by rw [← h,hz]; simp)
  rw [← h, Padic.valuation_mul hd (pow_ne_zero _ hw), Padic.valuation_pow] at hj
  obtain ⟨i, hi⟩ := ho
  simp only [Nat.cast_ofNat] at hj
  omega

theorem unequal_norms {p : ℕ} [Fact p.Prime] (hp : p % 8 = 3)
    (a b w : ℚ_[p]) (hn : ‖b‖ < ‖a‖) : w^2 ≠ 2 * (a^2+b^2) := by
  intro he
  have ha : a ≠ 0 := by intro h; simp [h] at hn; exact (not_lt_of_ge (norm_nonneg b)) hn
  let t : ℤ_[p] := ⟨b/a, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ha)).mpr hn.le⟩
  have ht : ‖t‖ < 1 := by change ‖b/a‖ < 1; rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr ha)).mpr hn
  have hv : (w/a)^2 = 2*(1+(t : ℚ_[p])^2) := by
    change (w/a)^2 = 2*(1+(b/a)^2)
    field_simp [ha]; linear_combination he
  have ht' : ‖(t : ℚ_[p])‖ ≤ 1 := t.property
  have hb : ‖1+(t : ℚ_[p])^2‖ ≤ 1 := (Padic.nonarchimedean _ _).trans
    (max_le (by simp) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht'))
  have htwo : ‖(2 : ℚ_[p])‖ ≤ 1 := (2 : ℤ_[p]).property
  have hw : ‖w/a‖ ≤ 1 := by
    have hh := congrArg norm hv
    rw [norm_pow, norm_mul] at hh
    have bound := mul_le_mul htwo hb (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (w/a)]
  let W : ℤ_[p] := ⟨w/a, hw⟩
  have H : W^2 = 2*(1+t^2) := Subtype.ext hv
  have hred : PadicInt.toZMod t = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact PadicInt.mem_nonunits.mpr ht
  have hs : (PadicInt.toZMod W)^2 = 2 := by
    simpa [hred, map_ofNat] using congrArg PadicInt.toZMod H
  have hr := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mp
    ⟨PadicInt.toZMod W, by rw [← hs, pow_two]⟩
  omega

theorem dual_two {p : ℕ} [Fact p.Prime] (hp : p % 8 = 3)
    (u v w : ℚ_[p]) (huv : u ≠ 0 ∨ v ≠ 0) :
    2*w^2 ≠ 2^2*u^4 + 4*(p : ℚ_[p])^2*v^4 := by
  intro he
  have h : w^2 = 2*((u^2)^2 + ((p : ℚ_[p])*v^2)^2) := by linear_combination he/2
  have pp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ne : ‖u^2‖ ≠ ‖(p : ℚ_[p])*v^2‖ := by
    intro hn
    rcases eq_or_ne u 0 with rfl | hu
    · simp at hn; tauto
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hu] at hn
    rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ hu),
      Padic.norm_eq_zpow_neg_valuation (mul_ne_zero pp (pow_ne_zero _ hv))] at hn
    have base : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hvv := (zpow_right_strictMono₀ base).injective hn
    rw [Padic.valuation_mul pp (pow_ne_zero _ hv), Padic.valuation_p,
      Padic.valuation_pow, Padic.valuation_pow] at hvv
    simp only [Nat.cast_ofNat] at hvv
    omega
  rcases lt_or_gt_of_ne ne with H | H
  · exact unequal_norms hp _ _ w H (by simpa [add_comm] using h)
  · exact unequal_norms hp _ _ w H h

end PrimeTwist
#print axioms PrimeTwist.norm_form

#print axioms PrimeTwist.dual_odd_valuation

#print axioms PrimeTwist.dual_two

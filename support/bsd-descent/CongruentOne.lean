import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CongruentOne

-- Homogeneous quartic for squareclass d on y² = x³ + b x.
def cover {R : Type*} [CommRing R] (b d u v w : R) : Prop :=
  d * w^2 = d^2 * u^4 + b * v^4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem even_candidates_fail :
    ∀ d u v w : ZMod 8, (d = 2 ∨ d = -2) →
      (u.val % 2 = 1 ∨ v.val % 2 = 1) → ¬ cover (-1) d u v w := by
  intro d
  rintro u v w (rfl | rfl)
  all_goals revert u v w
  all_goals unfold cover
  all_goals decide

theorem padic_even_candidates_fail (d u v w : ℤ_[2]) (hd : d = 2 ∨ d = -2)
    (primitive : IsUnit u ∨ IsUnit v) : ¬ cover (-1) d u v w := by
  let r : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have odd (t : ℤ_[2]) (ht : IsUnit t) : (r t).val % 2 = 1 := by
    obtain ⟨a, ha⟩ := ht
    have inv : r t * r (↑a⁻¹) = 1 := by rw [← ha, ← map_mul]; simp
    exact (by decide : ∀ x y : ZMod 8, x * y = 1 → x.val % 2 = 1) _ _ inv
  intro h
  have hm := congrArg r h
  apply even_candidates_fail (r d) (r u) (r v) (r w)
  · rcases hd with rfl | rfl
    · exact Or.inl (map_ofNat r 2)
    · exact Or.inr (by rw [map_neg, map_ofNat])
  · exact primitive.imp (odd u) (odd v)
  · simpa [cover] using hm

theorem field_even_candidates_fail (d u v w : ℚ_[2]) (hd : d = 2 ∨ d = -2)
    (huv : u ≠ 0 ∨ v ≠ 0) : ¬ cover (-1) d u v w := by
  intro h
  obtain ⟨t, ht, htu, htv, heq⟩ :
      ∃ t : ℚ_[2], t ≠ 0 ∧ ‖u‖ ≤ ‖t‖ ∧ ‖v‖ ≤ ‖t‖ ∧ (u = t ∨ v = t) := by
    rcases le_total ‖u‖ ‖v‖ with H | H
    · exact ⟨v, fun hv => by simp [hv] at H; tauto, H, le_rfl, Or.inr rfl⟩
    · exact ⟨u, fun hu => by simp [hu] at H; tauto, le_rfl, H, Or.inl rfl⟩
  let U : ℤ_[2] := ⟨u/t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr htu⟩
  let V : ℤ_[2] := ⟨v/t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr htv⟩
  let z := w/t^2
  have hz : cover (-1 : ℚ_[2]) d U V z := by
    change d * (w/t^2)^2 = d^2 * (u/t)^4 + -1 * (v/t)^4
    unfold cover at h
    field_simp [ht]; linear_combination h
  have dn : ‖d‖ = 1/2 := by
    have hp := Padic.norm_p (p := 2)
    rcases hd with rfl | rfl <;> simpa [one_div] using hp
  have hzle : ‖z‖ ≤ 1 := by
    have bound := Padic.nonarchimedean (d^2 * (U : ℚ_[2])^4) (-1 * (V : ℚ_[2])^4)
    rw [← (show d * z^2 = _ from hz), norm_mul, norm_pow, dn] at bound
    have bu : ‖(U : ℚ_[2])‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) U.property
    have bv : ‖(V : ℚ_[2])‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) V.property
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_mul, dn] at bound
    have hh : ‖z‖ < 2 := by
      rcases le_max_iff.mp bound with H | H <;> nlinarith [norm_nonneg z]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one z 1).mp (by simpa using hh)
  let W : ℤ_[2] := ⟨z, hzle⟩
  have prim : IsUnit U ∨ IsUnit V := by
    rcases heq with h | h
    · left; apply PadicInt.isUnit_iff.mpr; change ‖u/t‖ = 1; simp [h, ht]
    · right; apply PadicInt.isUnit_iff.mpr; change ‖v/t‖ = 1; simp [h, ht]
  rcases hd with rfl | rfl
  · apply padic_even_candidates_fail 2 U V W (Or.inl rfl) prim
    exact Subtype.ext hz
  · apply padic_even_candidates_fail (-2) U V W (Or.inr rfl) prim
    exact Subtype.ext hz

theorem twist_even_candidates_fail (c q : ℤ_[2]) (hc : IsUnit c) (hq : IsUnit q)
    (u v w : ℚ_[2]) (huv : u ≠ 0 ∨ v ≠ 0) :
    ¬ cover (-((q : ℚ_[2])^2)) (2*(c : ℚ_[2])) u v w := by
  let d : ℚ_[2] := 2*c
  let b : ℚ_[2] := -((q : ℚ_[2])^2)
  intro h
  obtain ⟨t, ht, htu, htv, heq⟩ :
      ∃ t : ℚ_[2], t ≠ 0 ∧ ‖u‖ ≤ ‖t‖ ∧ ‖v‖ ≤ ‖t‖ ∧ (u = t ∨ v = t) := by
    rcases le_total ‖u‖ ‖v‖ with H | H
    · exact ⟨v, fun hv => by simp [hv] at H; tauto, H, le_rfl, Or.inr rfl⟩
    · exact ⟨u, fun hu => by simp [hu] at H; tauto, le_rfl, H, Or.inl rfl⟩
  let U : ℤ_[2] := ⟨u/t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr htu⟩
  let V : ℤ_[2] := ⟨v/t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).mpr htv⟩
  let z := w/t^2
  have hz : cover b d U V z := by
    change d * (w/t^2)^2 = d^2 * (u/t)^4 + b * (v/t)^4
    unfold cover at h
    field_simp [ht]; linear_combination h
  have dn : ‖d‖ = 1/2 := by
    have hp := Padic.norm_p (p := 2)
    change ‖2 * (c : ℚ_[2])‖ = 1/2
    rw [norm_mul, (show ‖(c : ℚ_[2])‖ = 1 from PadicInt.isUnit_iff.mp hc), mul_one]
    simpa [one_div] using hp
  have bn : ‖b‖ = 1 := by
    change ‖-((q : ℚ_[2])^2)‖ = 1
    rw [norm_neg, norm_pow, (show ‖(q : ℚ_[2])‖ = 1 from PadicInt.isUnit_iff.mp hq), one_pow]
  have hzle : ‖z‖ ≤ 1 := by
    have bound := Padic.nonarchimedean (d^2 * (U : ℚ_[2])^4) (b * (V : ℚ_[2])^4)
    rw [← (show d * z^2 = _ from hz), norm_mul, norm_pow, dn] at bound
    have bu : ‖(U : ℚ_[2])‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) U.property
    have bv : ‖(V : ℚ_[2])‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) V.property
    simp only [norm_mul, norm_pow, bn, one_mul, dn] at bound
    have hh : ‖z‖ < 2 := by
      rcases le_max_iff.mp bound with H | H <;> nlinarith [norm_nonneg z]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one z 1).mp (by simpa using hh)
  let W : ℤ_[2] := ⟨z, hzle⟩
  have prim : IsUnit U ∨ IsUnit V := by
    rcases heq with h | h
    · left; apply PadicInt.isUnit_iff.mpr; change ‖u/t‖ = 1; simp [h, ht]
    · right; apply PadicInt.isUnit_iff.mpr; change ‖v/t‖ = 1; simp [h, ht]
  have H : cover (-(q^2)) (2*c) U V W := Subtype.ext hz
  let r : ℤ_[2] →+* ZMod 8 := PadicInt.toZModPow 3
  have odd (x : ℤ_[2]) (hx : IsUnit x) : (r x).val % 2 = 1 := by
    obtain ⟨a, ha⟩ := hx
    have inv : r x * r (↑a⁻¹) = 1 := by rw [← ha, ← map_mul]; simp
    exact (by decide : ∀ x y : ZMod 8, x * y = 1 → x.val % 2 = 1) _ _ inv
  have dc : 2*r c = 2 ∨ 2*r c = -2 :=
    (by decide : ∀ x : ZMod 8, x.val % 2 = 1 → 2*x = 2 ∨ 2*x = -2) _ (odd c hc)
  have qc : (r q)^2 = 1 :=
    (by decide : ∀ x : ZMod 8, x.val % 2 = 1 → x^2 = 1) _ (odd q hq)
  apply even_candidates_fail (2*r c) (r U) (r V) (r W) dc (prim.imp (odd U) (odd V))
  simpa [cover, map_ofNat, qc] using congrArg r H

theorem negative_candidates_fail (d u v w : ℝ) (hd : d < 0)
    (huv : u ≠ 0 ∨ v ≠ 0) : ¬ cover 4 d u v w := by
  intro h
  unfold cover at h
  have hw : d * w^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg _)
  have hd2 : 0 < d^2 := sq_pos_of_neg hd
  rcases huv with hu | hv
  · have hp : 0 < u^4 := by positivity
    nlinarith [mul_pos hd2 hp, sq_nonneg (v^2)]
  · have hp : 0 < v^4 := by positivity
    nlinarith [mul_nonneg hd2.le (sq_nonneg (u^2)), sq_nonneg (u^2)]

theorem surviving_classes_have_points :
    cover (-1 : ℚ) 1 1 0 1 ∧ cover (-1 : ℚ) (-1) 0 1 1 ∧
    cover (4 : ℚ) 1 1 0 1 ∧ cover (4 : ℚ) 2 1 1 2 := by
  norm_num [cover]

theorem twist_rational_witnesses (q : ℚ) :
    cover (-q^2) 1 1 0 1 ∧ cover (-q^2) (-1) 0 1 q ∧
    cover (-q^2) q 1 1 0 ∧ cover (-q^2) (-q) 1 1 0 ∧
    cover (4*q^2) 1 1 0 1 := by
  simp [cover]

theorem twist_negative_dual (q d u v w : ℝ) (hq : q ≠ 0) (hd : d < 0)
    (huv : u ≠ 0 ∨ v ≠ 0) : ¬ cover (4*q^2) d u v w := by
  intro h
  unfold cover at h
  have hw : d * w^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd.le (sq_nonneg _)
  have hd2 : 0 < d^2 := sq_pos_of_neg hd
  have hq2 : 0 < 4*q^2 := by positivity
  rcases huv with hu | hv
  · have H : 0 < d^2*u^4 := by positivity
    have V : 0 ≤ 4*q^2*v^4 := by positivity
    linarith
  · have H : 0 < 4*q^2*v^4 := by positivity
    have U : 0 ≤ d^2*u^4 := by positivity
    linarith

end CongruentOne
#print axioms CongruentOne.even_candidates_fail
#print axioms CongruentOne.negative_candidates_fail
#print axioms CongruentOne.surviving_classes_have_points

#print axioms CongruentOne.padic_even_candidates_fail

#print axioms CongruentOne.field_even_candidates_fail

#print axioms CongruentOne.twist_even_candidates_fail

#print axioms CongruentOne.twist_rational_witnesses
#print axioms CongruentOne.twist_negative_dual

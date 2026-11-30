import SquareclassSupport
import TwistCertificate
import Mathlib.Data.Nat.Squarefree

namespace TwistCertificate

def LocallySoluble (b d : ℤ) : Prop :=
  Point ℝ b d ∧ ∀ (q : ℕ) [Fact q.Prime], Point ℚ_[q] b d

theorem support (b d : ℤ) (N : ℕ) (hn : N ≠ 0) (hb : b ≠ 0)
    (hd : d ≠ 0) (hs : Squarefree d.natAbs)
    (hbN : ∀ q : ℕ, q.Prime → q ∣ b.natAbs → q ∣ N)
    (H : LocallySoluble b d) : d.natAbs ∣ N := by
  apply (Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr hd) hn).mp
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    have bd := hs.natFactorization_le_one q
    by_cases qN : q ∣ N
    · have pos := hq.factorization_pos_of_dvd hn qN
      omega
    have qb : ¬ q ∣ b.natAbs := fun h => qN (hbN q hq h)
    obtain ⟨u,v,w,h0,h⟩ := H.2 q
    have bv : (b : ℚ_[q]).valuation = 0 := by
      rw [Padic.valuation_intCast,padicValInt,padicValNat.eq_zero_of_not_dvd qb]; rfl
    have ev := SquareclassSupport.unit_coefficient (b : ℚ_[q]) d u v w
      (by exact_mod_cast hb) bv (by exact_mod_cast hd) h0 h
    rw [Padic.valuation_intCast,padicValInt,← Nat.factorization_def _ hq] at ev
    obtain ⟨k,hk⟩ := ev
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

theorem candidates_of_dvd (p : ℕ) [Fact p.Prime] (d : ℤ)
    (h : d.natAbs ∣ 2*p) : Candidates p d := by
  have cases : d.natAbs = 1 ∨ d.natAbs = 2 ∨ d.natAbs = p ∨ d.natAbs = 2*p := by
    by_cases hd : 2 ∣ d.natAbs
    · obtain ⟨k,hk⟩ := hd
      rw [hk] at h
      have hkp := (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
      omega
    · have co := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm
      have hkp := (Nat.dvd_prime (Fact.out : p.Prime)).mp (co.dvd_of_dvd_mul_left h)
      omega
  have sign := Int.natAbs_eq d
  simp [Candidates]
  omega

private theorem supported_candidates (p : ℕ) [Fact p.Prime]
    (d : ℤ) (hd : d ≠ 0) (hs : Squarefree d.natAbs) :
    (LocallySoluble (-(p : ℤ)^2) d → Candidates p d) ∧
    (LocallySoluble (4*(p : ℤ)^2) d → Candidates p d) := by
  have pp := (Fact.out : p.Prime).ne_zero
  have pos : (p : ℤ) ≠ 0 := by exact_mod_cast pp
  constructor
  · intro H
    apply candidates_of_dvd p d
    apply support (-(p : ℤ)^2) d (2*p) (mul_ne_zero (by decide) pp) (neg_ne_zero.mpr (pow_ne_zero _ pos)) hd hs _ H
    intro q hq h
    simp only [Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_natCast] at h
    exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow h) 2
  · intro H
    apply candidates_of_dvd p d
    apply support (4*(p : ℤ)^2) d (2*p) (mul_ne_zero (by decide) pp) (mul_ne_zero (by decide) (pow_ne_zero _ pos)) hd hs _ H
    intro q hq h
    have hh : q ∣ 4*p^2 := by simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (4 : ℤ).natAbs = 4 by decide] using h
    have he : 4*p^2 = (2*p)^2 := by ring
    exact hq.dvd_of_dvd_pow (he ▸ hh)

theorem squarefree_descent (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (d : ℤ) (hd : d ≠ 0) (hs : Squarefree d.natAbs) :
    (LocallySoluble (-(p : ℤ)^2) d → Point ℚ (-(p : ℤ)^2) d) ∧
    (LocallySoluble (4*(p : ℤ)^2) d → d = 1) := by
  obtain ⟨a,b⟩ := supported_candidates p d hd hs
  exact ⟨fun H => original p hp d (a H) (H.2 2), fun H => dual p hp d (b H) H.1 (H.2 p)⟩

def DescentPrime (p : ℕ) : Prop :=
  p % 8 = 3 ∨ (p % 4 = 3 ∧ Point ℚ (4*(p : ℤ)^2) 2)

theorem squarefree_points (p : ℕ) [Fact p.Prime] (hp : DescentPrime p)
    (d : ℤ) (hd : d ≠ 0) (hs : Squarefree d.natAbs) :
    (LocallySoluble (-(p : ℤ)^2) d → Point ℚ (-(p : ℤ)^2) d) ∧
    (LocallySoluble (4*(p : ℤ)^2) d → Point ℚ (4*(p : ℤ)^2) d) := by
  rcases hp with h | ⟨h,two⟩
  · obtain ⟨a,b⟩ := squarefree_descent p h d hd hs
    refine ⟨a,fun H => ?_⟩
    obtain rfl := b H
    exact ⟨1,0,1,Or.inl one_ne_zero,by simp [CongruentOne.cover]⟩
  · obtain ⟨a,b⟩ := supported_candidates p d hd hs
    exact ⟨fun H => original_odd p (by omega) d (a H) (H.2 2),
      fun H => dual_of_two_witness p h d two (b H) H.1 (H.2 p)⟩

end TwistCertificate
#print axioms TwistCertificate.support
#print axioms TwistCertificate.candidates_of_dvd

#print axioms TwistCertificate.squarefree_descent

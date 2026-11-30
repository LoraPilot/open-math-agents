import PrimeTwist
import CongruentOne

namespace TwistCertificate

def Point (K : Type*) [Field K] (b d : ℤ) : Prop :=
  ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ CongruentOne.cover (b : K) (d : K) u v w

def Candidates (p : ℕ) (d : ℤ) : Prop :=
  d ∈ ([1,-1,2,-2,p,-(p : ℤ),2*p,-(2*(p : ℤ))] : List ℤ)

theorem original_candidates (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (d : ℤ)
    (hd : Candidates p d) (localPoint : Point ℚ_[2] (-(p : ℤ)^2) d) :
    d = 1 ∨ d = -1 ∨ d = p ∨ d = -(p : ℤ) := by
  obtain ⟨u,v,w,huv,h⟩ := localPoint
  have oddp : IsUnit (p : ℤ_[2]) := by
    apply PadicInt.isUnit_iff.mpr
    rw [PadicInt.norm_natCast_eq_one_iff, Nat.prime_two.coprime_iff_not_dvd]
    omega
  have excl (c : ℤ_[2]) (hc : IsUnit c) : ¬ CongruentOne.cover (-((p : ℚ_[2])^2))
      (2*(c : ℚ_[2])) u v w := CongruentOne.twist_even_candidates_fail c p hc oddp u v w huv
  simp only [Candidates,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · tauto
  · tauto
  · exact False.elim (excl 1 isUnit_one (by simpa using h))
  · exact False.elim (excl (-1) isUnit_one.neg (by simpa using h))
  · tauto
  · tauto
  · exact False.elim (excl p oddp (by simpa using h))
  · exact False.elim (excl (-p) oddp.neg (by simpa using h))

theorem original_odd (p : ℕ) [Fact p.Prime] (hp : p % 2 = 1) (d : ℤ)
    (hd : Candidates p d) (localPoint : Point ℚ_[2] (-(p : ℤ)^2) d) :
    Point ℚ (-(p : ℤ)^2) d := by
  obtain ⟨a,b,c,e,_⟩ := CongruentOne.twist_rational_witnesses (p : ℚ)
  rcases original_candidates p hp d hd localPoint with rfl|rfl|rfl|rfl
  · exact ⟨1,0,1,Or.inl one_ne_zero,by simpa using a⟩
  · exact ⟨0,1,p,Or.inr one_ne_zero,by simpa using b⟩
  · exact ⟨1,1,0,Or.inl one_ne_zero,by simpa using c⟩
  · exact ⟨1,1,0,Or.inl one_ne_zero,by simpa using e⟩

theorem original (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) (d : ℤ)
    (hd : Candidates p d) (localPoint : Point ℚ_[2] (-(p : ℤ)^2) d) :
    Point ℚ (-(p : ℤ)^2) d := original_odd p (by omega) d hd localPoint

theorem dual_candidates (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (d : ℤ)
    (hd : Candidates p d) (realPoint : Point ℝ (4*(p : ℤ)^2) d)
    (localPoint : Point ℚ_[p] (4*(p : ℤ)^2) d) : d = 1 ∨ d = 2 := by
  obtain ⟨u,v,w,huv,h⟩ := localPoint
  obtain ⟨a,b,c,hab,H⟩ := realPoint
  have pr : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have nn : 0 ≤ d := by
    by_contra! hn
    exact CongruentOne.twist_negative_dual p d a b c pr.ne' (by exact_mod_cast hn) hab (by simpa using H)
  have pp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have vp : (p : ℚ_[p]).valuation = 1 := Padic.valuation_p
  have vt : (2 : ℚ_[p]).valuation = 0 := by
    rw [show (2 : ℚ_[p]) = ((2 : ℕ) : ℚ_[p]) by rfl, Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (by intro z; have := Nat.le_of_dvd (by decide : 0 < 2) z; omega)]
    rfl
  have posp : 0 < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Candidates,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · omega
  · exact Or.inr rfl
  · omega
  · apply False.elim
    exact PrimeTwist.dual_odd_valuation (by omega) p u v w pp (by rw [vp]; decide) huv
      (by simpa [CongruentOne.cover] using h)
  · omega
  · apply False.elim
    apply PrimeTwist.dual_odd_valuation (by omega) (2*p) u v w (mul_ne_zero (by norm_num) pp) _ huv
    · simpa [CongruentOne.cover] using h
    · rw [Padic.valuation_mul (by norm_num : (2 : ℚ_[p]) ≠ 0) pp, vt, vp]; decide
  · omega

theorem dual (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) (d : ℤ)
    (hd : Candidates p d) (realPoint : Point ℝ (4*(p : ℤ)^2) d)
    (localPoint : Point ℚ_[p] (4*(p : ℤ)^2) d) : d = 1 := by
  rcases dual_candidates p (by omega) d hd realPoint localPoint with h | rfl
  · exact h
  · obtain ⟨u,v,w,huv,h⟩ := localPoint
    exact False.elim (PrimeTwist.dual_two hp u v w huv (by simpa [CongruentOne.cover] using h))

theorem seven_dual_two : Point ℚ (4*(7 : ℤ)^2) 2 :=
  ⟨1,1,10,Or.inl one_ne_zero,by norm_num [CongruentOne.cover]⟩

theorem dual_of_two_witness (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (d : ℤ)
    (two : Point ℚ (4*(p : ℤ)^2) 2) (hd : Candidates p d)
    (realPoint : Point ℝ (4*(p : ℤ)^2) d) (localPoint : Point ℚ_[p] (4*(p : ℤ)^2) d) :
    Point ℚ (4*(p : ℤ)^2) d := by
  rcases dual_candidates p hp d hd realPoint localPoint with rfl | rfl
  · exact ⟨1,0,1,Or.inl one_ne_zero,by simp [CongruentOne.cover]⟩
  · exact two

end TwistCertificate
#print axioms TwistCertificate.original
#print axioms TwistCertificate.dual

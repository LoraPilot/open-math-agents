import QuarticNormObstruction
import TangentValuation

/-! A unit represented by a ramified quadratic norm reduces to a square. -/

namespace DyadicDescent
open IsLocalRing

theorem residue_square_of_ramified_norm {F Γ R : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [IsLocalRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (r x y : F) (b : R)
    (unit : IsUnit b) (odd : ¬ IsSquare (ν r)) (norm : x^2-r*y^2=algebraMap R F b) :
    IsSquare (residue R b) := by
  let j := algebraMap R F
  have ub : ν (j b)=1 := ints.one_of_isUnit unit
  have val : ν (r*y^2)<1 := by
    by_cases hy : y=0
    · simp [hy]
    have ny := (map_ne_zero ν).mpr hy
    have no (z : Γ) (h : ν (r*y^2)=z^2) : False := by
      apply odd
      refine ⟨z/ν y,?_⟩
      rw [←pow_two,div_pow,eq_div_iff (pow_ne_zero _ ny)]
      simpa using h
    rcases lt_trichotomy (ν (r*y^2)) 1 with h|h|h
    · exact h
    · exact (no 1 (by simpa using h)).elim
    · have eq : j b+r*y^2=x^2 := by linear_combination -norm
      have hv := congrArg ν eq
      rw [ν.map_add_eq_of_lt_right (ub ▸ h),map_pow] at hv
      exact (no _ hv).elim
  have eq : j b+r*y^2=x^2 := by linear_combination -norm
  have vx := congrArg ν eq
  rw [ν.map_add_eq_of_lt_left (ub ▸ val),ub,map_pow] at vx
  have small : ν x ≤ 1 := by
    by_contra! big
    exact (ne_of_gt (one_lt_pow₀ big (by decide : (2:ℕ) ≠ 0))) vx.symm
  obtain ⟨X,hX⟩ := ints.exists_of_le_one small
  obtain ⟨D,hD⟩ := ints.exists_of_le_one val.le
  have red : residue R D=0 := by
    by_contra h
    have one := ints.one_of_isUnit ((residue_ne_zero_iff_isUnit D).mp h)
    rw [hD] at one
    exact val.ne one
  have integral : X^2-D=b := ints.hom_inj (by simpa [map_sub,map_pow,hX,hD] using norm)
  refine ⟨residue R X,?_⟩
  rw [←integral,map_sub,map_pow,red,sub_zero,pow_two]

theorem ramified_residue_excludes_quartic {K F : Type} {Γ R : Type*} [Field K] [Field F]
    [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (a b r : K) (nr : r ≠ 0) (B : R) (unit : IsUnit B)
    (coeff : algebraMap R F B=algebraMap K F b)
    (odd : ¬ IsSquare (ν (algebraMap K F r))) (bad : ¬ IsSquare (residue R B)) :
    ¬ LocallySolubleQuartic F a b r := by
  intro sol
  obtain ⟨x,y,eq⟩ := norm_of_soluble_ratio_quartic a b r nr sol
  exact bad (residue_square_of_ramified_norm ν ints _ x y B unit odd (eq.trans coeff.symm))

end DyadicDescent
#print axioms DyadicDescent.residue_square_of_ramified_norm

#print axioms DyadicDescent.ramified_residue_excludes_quartic

import RamifiedNormResidue

/-! Away from residue characteristic three, simultaneous ramification in the
two zero-j descent labels forces minus one to be a residue square. -/
namespace DyadicDescent
open IsLocalRing

theorem quartic_ramified_unit_factor {K F : Type} {Γ R : Type*}
    [Field K] [Field F] [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (B : R) (a b c d : K) (unit : IsUnit B) (nc : c ≠ 0) (nd : d ≠ 0)
    (coef : algebraMap K F b = algebraMap R F B*(algebraMap K F c)^2)
    (sol : LocallySolubleQuartic F a b d) (odd : ¬ IsSquare (ν (algebraMap K F d))) :
    IsSquare (residue R B) := by
  let j := algebraMap K F
  have nC : j c ≠ 0 := (map_ne_zero j).mpr nc
  obtain ⟨x,y,h⟩ := norm_of_soluble_ratio_quartic a b d nd sol
  apply residue_square_of_ramified_norm ν ints (j d) (x/j c) (y/j c) B unit odd
  change x^2-j d*y^2=j b at h
  rw [coef] at h
  field_simp [nC]
  linear_combination h

theorem zero_j_joint_ramification {K F : Type} {Γ R : Type*}
    [Field K] [Field F] [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (three : IsUnit (3:R)) (c r s : K) (nc : c ≠ 0) (nr : r ≠ 0) (ns : s ≠ 0)
    (forward : LocallySolubleQuartic F (3*c) (3*c^2) r)
    (dual : LocallySolubleQuartic F (-6*c) (-3*c^2) s)
    (oddR : ¬ IsSquare (ν (algebraMap K F r))) (oddS : ¬ IsSquare (ν (algebraMap K F s))) :
    IsSquare (-1 : ResidueField R) := by
  obtain ⟨x,hx⟩ := quartic_ramified_unit_factor ν ints 3 _ _ c _ three nc nr (by simp [map_ofNat]) forward oddR
  obtain ⟨y,hy⟩ := quartic_ramified_unit_factor ν ints (-3) _ _ c _ three.neg nc ns (by simp [map_ofNat]) dual oddS
  have nx : x ≠ 0 := by
    intro h
    exact (three.map (residue R)).ne_zero (by simpa [h] using hx)
  refine ⟨y/x,?_⟩
  rw [div_mul_div_comm,eq_div_iff (mul_ne_zero nx nx),←hx,←hy,map_neg]
  ring

end DyadicDescent
#print axioms DyadicDescent.zero_j_joint_ramification

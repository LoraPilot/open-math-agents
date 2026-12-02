import ZeroJRamifiedLabels
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Separate forward and dual labels above rational primes congruent to
three modulo four, including primes of odd residue degree. -/
namespace DyadicDescent
open IsLocalRing

theorem zero_j_disjoint_at_odd_residue_degree {K F : Type} {Γ R : Type*}
    [Field K] [Field F] [CharZero F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
    [CommRing R] [IsLocalRing R] [Algebra R F] (ν : Valuation F Γ) (ints : ν.Integers R)
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) (ResidueField R)]
    [FiniteDimensional (ZMod p) (ResidueField R)]
    (degree : Odd (Module.finrank (ZMod p) (ResidueField R))) (hp : p % 4 = 3)
    (three : IsUnit (3:R)) (c r s : K) (nc : c ≠ 0) (nr : r ≠ 0) (ns : s ≠ 0)
    (forward : LocallySolubleQuartic F (3*c) (3*c^2) r)
    (dual : LocallySolubleQuartic F (-6*c) (-3*c^2) s) :
    IsSquare (ν (algebraMap K F r)) ∨ IsSquare (ν (algebraMap K F s)) := by
  by_contra! h
  obtain ⟨x,hx⟩ := zero_j_joint_ramification ν ints three c r s nc nr ns forward dual h.1 h.2
  have eq : algebraMap (ZMod p) (ResidueField R) (-1) = x*x := by simpa using hx
  have norm := congrArg (Algebra.norm (ZMod p)) eq
  rw [Algebra.norm_algebraMap,degree.neg_one_pow,map_mul] at norm
  exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_,norm⟩) hp

end DyadicDescent
#print axioms DyadicDescent.zero_j_disjoint_at_odd_residue_degree

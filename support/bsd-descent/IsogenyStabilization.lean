import IsogenyDegreeBound
import DualSha
import UniversalTwoTest

/-! The dyadic stabilization levels of the two isogenous curves differ by
at most one, with no prime-family or Sha-kernel hypothesis. -/

namespace IsogenyFiber
open DyadicDescent

private theorem shift_no_growth {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (double : ∀ x, g (f x) = 2 • x) (n : ℕ)
    (stop : ∀ y : B, (2^(n+1) : ℕ) • y = 0 → (2^n : ℕ) • y = 0)
    (x : A) (kill : (2^(n+1+1) : ℕ) • x = 0) : (2^(n+1) : ℕ) • x = 0 :=
  stabilization_shift_of_degree f g 1 1 (by decide) (by simpa using double) n stop x kill

theorem isogeny_no_growth_shift (a : ℚ) (ha : a ≠ 0) (n : ℕ) :
    (NoGrowthAt (curve a) n → NoGrowthAt (curve (-4*a)) (n+1)) ∧
    (NoGrowthAt (curve (-4*a)) n → NoGrowthAt (curve a) (n+1)) :=
  ⟨shift_no_growth _ _ (isogeny_comp_dual_on_sha a ha) n,
   shift_no_growth _ _ (dual_comp_on_sha a ha) n⟩

end IsogenyFiber
#print axioms IsogenyFiber.isogeny_no_growth_shift

import PrimeSha

/-! The normalized dual embeds Sha of the isogenous curve into the group
already treated by prime descent. Its entire dyadic torsion is trivial. -/

namespace IsogenyFiber

theorem prime_isogenous_sha_layer_card_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p) (n : ℕ) :
    Nat.card {S : (curve (4*(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  let a := -(p : ℚ)^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  rw [show 4*(p : ℚ)^2 = -4*a by dsimp [a]; ring]
  let f := shaMorphism (dualMorphism a ha)
  have trivial (S : (curve (-4*a)).tateShafarevich) (h : (2^n : ℕ) • S = 0) : S = 0 := by
    apply prime_dual_kernel_zero_of_certificate p hp a rfl ha S
    have one := prime_sha_layer_card_of_certificate p hp n
    obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp one
    have image : (2^n : ℕ) • f S = 0 := by rw [← map_nsmul,h,map_zero]
    exact congrArg Subtype.val (sub.elim ⟨f S,image⟩ ⟨0,smul_zero _⟩)
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext ((trivial _ x.2).trans (trivial _ y.2).symm)⟩,⟨⟨0,smul_zero _⟩⟩⟩

theorem prime_isogenous_sha_layer_card (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) (n : ℕ) :
    Nat.card {S : (curve (4*(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 :=
  prime_isogenous_sha_layer_card_of_certificate p (Or.inl hp) n

theorem seven_isogenous_sha_layer_card (n : ℕ) :
    Nat.card {S : (curve (4*(7 : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact prime_isogenous_sha_layer_card_of_certificate 7 (Or.inr ⟨by decide,TwistCertificate.seven_dual_two⟩) n

theorem sha_layers_of_nonsquare_abscissa (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (x y : ℚ) (eq : y^2 = x^3 + 4*(p : ℚ)^2*x) (ns : ¬ IsSquare x) (n : ℕ) :
    Nat.card {S : (curve (-(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 ∧
    Nat.card {S : (curve (4*(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  have cert : TwistCertificate.DescentPrime p :=
    Or.inr ⟨hp,TwistCertificate.dual_two_of_nonsquare_abscissa p hp x y eq ns⟩
  exact ⟨prime_sha_layer_card_of_certificate p cert n,prime_isogenous_sha_layer_card_of_certificate p cert n⟩

end IsogenyFiber
#print axioms IsogenyFiber.prime_isogenous_sha_layer_card
#print axioms IsogenyFiber.seven_isogenous_sha_layer_card
#print axioms IsogenyFiber.sha_layers_of_nonsquare_abscissa

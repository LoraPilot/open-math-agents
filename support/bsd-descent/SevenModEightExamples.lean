import PrimeIsogenousSha

/-! Explicit points on the remaining quartic certify both curves in each pair. -/

namespace IsogenyFiber

theorem seven_mod_eight_examples (p : ℕ) [Fact p.Prime]
    (hp : p ∈ [7,23,31,47,71,151]) (n : ℕ) :
    Nat.card {S : (curve (-(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 ∧
    Nat.card {S : (curve (4*(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  suffices h : TwistCertificate.DescentPrime p from
    ⟨prime_sha_layer_card_of_certificate p h n, prime_isogenous_sha_layer_card_of_certificate p h n⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals apply Or.inr; refine ⟨by decide,?_⟩
  · exact TwistCertificate.seven_dual_two
  · exact ⟨17,1,410,by decide,by norm_num [CongruentOne.cover]⟩
  · exact ⟨7,1,82,by decide,by norm_num [CongruentOne.cover]⟩
  · exact ⟨73,7,8210,by decide,by norm_num [CongruentOne.cover]⟩
  · exact ⟨7,1,122,by decide,by norm_num [CongruentOne.cover]⟩
  · exact ⟨23,1,778,by decide,by norm_num [CongruentOne.cover]⟩

end IsogenyFiber
#print axioms IsogenyFiber.seven_mod_eight_examples

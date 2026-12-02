import ConductorSevenEvenForward
import ConductorSevenForwardParity
import RealEmbeddingQuartic

namespace DyadicDescent
open NumberField IsDedekindDomain

/-- An infinite halving tower on the conductor-seven model cannot persist in its forward kernel. -/
theorem seven_no_persistent_forward {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : Module.finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2)
    (S : ℕ → (descentModel (3*(T:L)+1) (3*(T:L)^2+2*(T:L)-2)).tateShafarevich) :
    ¬ PersistentQuartic (3*(T:L)+1) (3*(T:L)^2+2*(T:L)-2) S := by
  rintro ⟨x,nx,inf,fin,fail,_⟩
  have even := fun v => seven_forward_even B T root gen x nx v (fin v)
  obtain ⟨c,hc⟩ := seven_even_forward_square B degree T root gen x nx even (fun e => by
    simpa only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] using
      quartic_at_real_embedding _ _ _ inf e) fin
  apply fail
  refine ⟨1,0,c,Or.inl one_ne_zero,?_⟩
  simp [hc,pow_two]

end DyadicDescent
#print axioms DyadicDescent.seven_no_persistent_forward

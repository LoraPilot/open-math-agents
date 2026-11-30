import FiniteIndexSurvival

/-! Non-CM single-generator cutoff. The numerical inputs are the linear index bound of
Rouse–Zureick-Brown (Corollary 1.3, https://arxiv.org/abs/1402.5997) and the dyadic part
of Lombardo–Tronto, Theorem 6.5 (https://arxiv.org/abs/2106.09950), for an infinite-order
point primitive modulo rational torsion. The inputs are explicit hypotheses here. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev V (j : ℕ) := ZMod (2^(j+4)) × ZMod (2^(j+4))

set_option maxHeartbeats 2000000 in
theorem single_generator_cutoff (E : Affine ℚ)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (k j : ℕ) (level : j=k+46)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    (Q : Unit → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (basisMap : V j →+ X E) (inj : Function.Injective basisMap)
    (covers : ∀ P : X E, (2^(j+4) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (H : AddSubgroup (Unit → V j))
    (F : Additive (torsionLevelKernel E (j+4)) →+ H) (onto : Function.Surjective F)
    (c : Additive (torsionLevelKernel E (j+4)) →+ V j)
    (hc : ∀ k, basisMap (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, basisMap ((F k).val i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (ρ : G →* (V j ≃ₗ[ZMod (2^(j+4))] V j))
    (action : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    (finite : ρ.range.index≠0) (joint : H.index≠0)
    (linearBound : ρ.range.index≤96) (kummerBound : H.index≤2^28) :
    ∃ g : torsionLevelKernel E (j+4), (∀ i, (X E).ρ g.val (Q i)=Q i) ∧
      (2^k : ℕ) • DescentPrincipal.inhom _ z g.val≠0 := by
  have bound : 4*ρ.range.index*(ρ.range.index^2*H.index*(2^k)) ≤ (4*96*(96^2*2^28))*(2^k) := by
    calc
      _ ≤ 4*96*(96^2*2^28*(2^k)) := Nat.mul_le_mul
        (Nat.mul_le_mul_left 4 linearBound)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left linearBound 2) kummerBound))
      _ = _ := by ring
  have small : 4*ρ.range.index*(ρ.range.index^2*H.index*(2^k)) < 2^(j+4) := by
    apply lt_of_le_of_lt bound
    rw [show j+4=50+k by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact survival_without_scalar17 E s nz bot step j (2^k) z rep tors Q rat basisMap inj covers
    H F onto c hc hF ρ action finite joint (by positivity) small


end DyadicDescent
#print axioms DyadicDescent.single_generator_cutoff

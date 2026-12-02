import CongruentSplitModel
import IsogenyExponentBound
import PrimeSha
import NumberFieldVariableChange

/-! A nonexceptional rational family with an explicit dyadic Sha exponent bound. -/
namespace DyadicDescent
open WeierstrassCurve

theorem congruent_split_prime_exponent (p : ℕ) [Fact p.Prime]
    (hp : TwistCertificate.DescentPrime p) :
    let E := descentModel (-6*(p : ℚ)) ((p : ℚ)^2)
    E.c₆ ≠ 0 ∧ ∀ x : E.tateShafarevich, (∃ k : ℕ, (2^k : ℕ) • x = 0) → 2 • x = 0 := by
  intro E
  have pn : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨nonexceptional,eq⟩ := congruent_split_model (p : ℚ) pn
  let a := -6*(p : ℚ)
  let b := (p : ℚ)^2
  have hb : b ≠ 0 := pow_ne_zero _ pn
  have hd : a^2-4*b ≠ 0 := by
    rw [show a^2-4*b = 32*b by dsimp [a,b]; ring]
    exact mul_ne_zero (by norm_num) hb
  let D := descentModel (-2*a) (a^2-4*b)
  let C : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num),-4*(p : ℚ),0,0⟩
  let : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    have disc : D.Δ = 2^18*(p : ℚ)^6 := by
      simp [D,a,b,descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [disc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ pn))⟩
  obtain ⟨f,inj⟩ : ∃ f : D.tateShafarevich →+ (IsogenyFiber.curve (-(p : ℚ)^2)).tateShafarevich,
      Function.Injective f := eq ▸ BSDRootTransport.sha_embedding_of_variable_change D C
  refine ⟨nonexceptional,fun x hx => ?_⟩
  apply descent_sha_exponent_bound a b hb hd 0 _ x hx
  rintro y ⟨k,hk⟩
  have one := IsogenyFiber.prime_sha_layer_card_of_certificate p hp k
  obtain ⟨sub,_⟩ := Nat.card_eq_one_iff_unique.mp one
  have killed : (2^k : ℕ) • f y = 0 := by rw [← map_nsmul,hk,map_zero]
  have zero := congrArg Subtype.val (sub.elim ⟨f y,killed⟩ ⟨0,smul_zero _⟩)
  simpa using inj (zero.trans f.map_zero.symm)

theorem congruent_split_prime_no_tower (p : ℕ) [Fact p.Prime]
    (hp : TwistCertificate.DescentPrime p) :
    let E := descentModel (-6*(p : ℚ)) ((p : ℚ)^2)
    ¬ ∃ s : ℕ → E.tateShafarevich, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧
      ∀ n, 2 • s (n+1) = s n := by
  intro E
  rintro ⟨s,nz,two,half⟩
  have killed : (2^2 : ℕ) • s 1 = 0 := by
    rw [pow_two,mul_smul,half 0,two]
  exact nz ((half 0).symm.trans ((congruent_split_prime_exponent p hp).2 (s 1) ⟨2,killed⟩))

end DyadicDescent
#print axioms DyadicDescent.congruent_split_prime_exponent
#print axioms DyadicDescent.congruent_split_prime_no_tower

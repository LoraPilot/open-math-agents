import KummerCoefficientAnnihilator

/-! A nonzero Sha tower imposes a dyadic divisibility threshold on every Kummer relation. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem tower_coefficient_depth (E : Affine ℚ) (scalar : HasScalar17 E)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (j D : ℕ)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E) (a : ι → ℕ)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (rel : ∀ k : G, (∀ P : X E, (2^(j+4) : ℕ) • P=0 → (X E).ρ k P=P) →
      D • DescentPrincipal.inhom _ z k=∑ i, a i • ((X E).ρ k (Q i)-Q i)) :
    2^j ∣ D := by
  have down (n : ℕ) : (2^n : ℕ) • s n=s 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,step,ih]
  have ord (n : ℕ) : addOrderOf (s n)=2^(n+1) := by
    apply addOrderOf_eq_prime_pow
    · rwa [down]
    · rw [pow_succ',mul_smul,down,bot]
  have h := coefficient_relation_kills_class E scalar (j+3) D z tors Q a rat rel
  rw [rep] at h
  have kill : (16*D : ℕ) • s (j+3)=0 := Subtype.ext h
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  rw [ord,show j+3+1=j+4 by omega,pow_add,show (2:ℕ)^4=16 by decide,mul_comm (2^j)] at dvd
  exact (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<16) dvd)

end DyadicDescent
#print axioms DyadicDescent.tower_coefficient_depth

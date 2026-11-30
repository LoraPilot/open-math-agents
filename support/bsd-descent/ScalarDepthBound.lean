import FiniteScalarIndex
import Mathlib.NumberTheory.Multiplicity

/-! The dyadic part of the finite scalar loss is bounded linearly by the linear image index. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev R (m : ℕ) := ZMod (2^(m+1))
private abbrev V (m : ℕ) := R m × R m



private theorem val_of_exact_division {x a : ℕ} (nz : x≠0) (lo : 2^a ∣ x) (hi : ¬ 2^(a+1) ∣ x) :
    padicValNat 2 x=a := by
  have := (padicValNat_dvd_iff_le nz).mp lo
  have := mt (padicValNat_dvd_iff_le nz).mpr hi
  omega

theorem scalar_five_valuation {e : ℕ} (pe : 0<e) :
    padicValNat 2 (5^e-1)=2+padicValNat 2 e := by
  have large : 1<(5:ℕ)^e := Nat.one_lt_pow pe.ne' (by decide)
  have even := padicValNat.pow_two_sub_one (x:=5) (n:=2*e) (by decide) (by decide)
    (by positivity) (even_two_mul e)
  have prod : (5:ℕ)^(2*e)-1=(5^e-1)*(5^e+1) := by
    rw [mul_comm 2 e,pow_mul,pow_two]
    generalize (5:ℕ)^e = x at large ⊢
    have hxx : 1 ≤ x*x := by nlinarith
    zify [large.le,hxx]; ring
  rw [prod,padicValNat.mul (by omega) (by positivity),padicValNat.mul (by decide : (2:ℕ)≠0) pe.ne'] at even
  have mod4 : (5:ℕ)^e % 4=1 := by simp [Nat.pow_mod]
  have one : padicValNat 2 (5^e+1)=1 := by
    have lo : 2^1 ∣ 5^e+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hi : ¬ 2^2 ∣ 5^e+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have := (padicValNat_dvd_iff_le (by positivity : 5^e+1≠0)).mp lo
    have := mt (padicValNat_dvd_iff_le (by positivity : 5^e+1≠0)).mpr hi
    omega
  rw [one] at even
  have h6 : padicValNat 2 (5+1)=1 := val_of_exact_division (by decide) (by decide) (by decide)
  have h4 : padicValNat 2 (5-1)=2 := val_of_exact_division (by decide) (by decide) (by decide)
  have h2 : padicValNat 2 2=1 := val_of_exact_division (by decide) (by decide) (by decide)
  omega

theorem tower_relation_index_bound (E : Affine ℚ)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (m D : ℕ) (pos : 0<D) (z : cocycles (X E) 1) (rep : π _ 1 z=(s m).val) (tors : ∀ g, (2^(m+1) : ℕ) • DescentPrincipal.inhom _ z g=0)
    (basisMap : V m →+ X E)
    (covers : ∀ P : X E, (2^(m+1) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (ρ : G →* (V m ≃ₗ[R m] V m)) (finite : ρ.range.index≠0)
    (act : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    {ι : Type*} [Fintype ι] (Q : ι → X E) (a : ι → ℕ)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(m+1) : ℕ) • Q i)=(2^(m+1) : ℕ) • Q i)
    (rel : ∀ k : G, (∀ P : X E, (2^(m+1) : ℕ) • P=0 → (X E).ρ k P=P) →
      D • DescentPrincipal.inhom _ z k=∑ i, a i • ((X E).ρ k (Q i)-Q i)) :
    2^(m+1) ≤ 4*ρ.range.index*D := by
  obtain ⟨e,pe,le,h⟩ := annihilator_of_image_index E m D z tors basisMap covers ρ finite act Q a rat rel
  rw [rep] at h
  have down (n : ℕ) : (2^n : ℕ) • s n=s 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,step,ih]
  have ord : addOrderOf (s m)=2^(m+1) := by
    apply addOrderOf_eq_prime_pow
    · rwa [down]
    · rw [pow_succ',mul_smul,down,bot]
  have kill : ((5^e-1)*D : ℕ) • s m=0 := Subtype.ext h
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  rw [ord] at dvd
  have large : 1<(5:ℕ)^e := Nat.one_lt_pow pe.ne' (by decide)
  have val := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by omega : 5^e-1≠0) pos.ne')).mp dvd
  rw [padicValNat.mul (by omega) pos.ne',scalar_five_valuation pe] at val
  have small : 2^(m+1) ∣ 4*e*D := by
    apply (padicValNat_dvd_iff_le (by positivity : 4*e*D≠0)).mpr
    rw [padicValNat.mul (by positivity) pos.ne',padicValNat.mul (by decide : 4≠0) pe.ne']
    have four : padicValNat 2 4=2 := val_of_exact_division (by decide) (by decide) (by decide)
    simpa only [four] using val
  exact (Nat.le_of_dvd (by positivity) small).trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 le))

end DyadicDescent
#print axioms DyadicDescent.tower_relation_index_bound

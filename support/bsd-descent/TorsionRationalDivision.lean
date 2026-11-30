import RationalDivisionKernel

/-! A finite exponent on rational points bounds the torsion level needed for all their divisions. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem fixes_division_of_torsion_point (E : Affine ℚ) (m D : ℕ) (hD : D ≠ 0)
    (A : X E) (g : G) (fixed : (X E).ρ g ((2^m : ℕ) • A)=(2^m : ℕ) • A)
    (order : D • ((2^m : ℕ) • A)=0) (deep : g ∈ torsionLevelKernel E (m+D.factorization 2)) :
    (X E).ρ g A=A := by
  let a := D.factorization 2
  let u := D / 2^a
  have eq : 2^a*u=D := Nat.ordProj_mul_ordCompl_eq_self _ _
  have cop : Nat.Coprime (2^m) u := (Nat.coprime_ordCompl Nat.prime_two hD).pow_left m
  have killed : (2^(m+a) : ℕ) • (u • A)=0 := by
    rw [pow_add,← mul_smul,mul_assoc,eq,mul_comm,mul_smul,order]
  have oddKill : u • ((X E).ρ g A-A)=0 := by
    rw [nsmul_sub,← map_nsmul,deep _ killed,sub_self]
  have twoKill : (2^m : ℕ) • ((X E).ρ g A-A)=0 := by
    rw [nsmul_sub,← map_nsmul,fixed,sub_self]
  have dvd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr twoKill)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr oddKill)
  have one := Nat.dvd_one.mp (cop.gcd_eq_one ▸ dvd)
  exact sub_eq_zero.mp (by simpa [one] using addOrderOf_nsmul_eq_zero ((X E).ρ g A-A))

theorem tower_image_after_rational_divisions (E : Affine ℚ) [E.IsElliptic]
    (scalar : HasScalar17 E)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T)
    (D : ℕ) (hD : D≠0) (ann : ∀ P : X E, (∀ g : G, (X E).ρ g P=P) → D • P=0)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0) (step : ∀ n, 2 • s (n+1)=s n) :
    ∃ z : ℕ → ContinuousCohomology.cocycles (X E) 1,
      (∀ n, ContinuousCohomology.π _ 1 (z n)=(s n).val) ∧
      ∀ n (T : X E), (2^(n+1) : ℕ) • T=0 → ∃ k : G,
        (∀ m (A : X E), (∀ g : G, (X E).ρ g ((2^m : ℕ) • A)=(2^m : ℕ) • A) → (X E).ρ k A=A) ∧
        DescentPrincipal.inhom _ (z (n+4)) k=T := by
  obtain ⟨z,rep,hit⟩ := tower_full_torsion_image E scalar trans s nz bot step
  refine ⟨z,rep,fun n T hT => ?_⟩
  obtain ⟨k,hk,eq⟩ := hit n 0 (by simp) T hT
  refine ⟨k,fun m A hA => ?_,by simpa using eq⟩
  apply fixes_division_of_torsion_point E m D hD A k (hA k) (ann _ hA)
  intro P hp
  apply hk (m+D.factorization 2) P
  rw [pow_succ',mul_smul,hp,smul_zero]

end DyadicDescent
#print axioms DyadicDescent.tower_image_after_rational_divisions

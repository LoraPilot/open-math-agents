import KummerCoefficientAnnihilator
import Mathlib.GroupTheory.Index

/-! A scalar for a single dyadic layer follows from its linear Galois image index. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev R (m : ℕ) := ZMod (2^(m+1))
private abbrev V (m : ℕ) := R m × R m

theorem finite_scalar_of_index (E : Affine ℚ) (m : ℕ) (basisMap : V m →+ X E)
    (covers : ∀ P : X E, (2^(m+1) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (ρ : G →* (V m ≃ₗ[R m] V m)) (finite : ρ.range.index≠0)
    (act : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p)) :
    ∃ e : ℕ, 0<e ∧ e≤ρ.range.index ∧ ∃ s : G, ∀ P : X E,
      (2^(m+1) : ℕ) • P=0 → (X E).ρ s P=P+(5^e-1 : ℕ) • P := by
  let u : (R m)ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right (m+1))
  let S : V m ≃ₗ[R m] V m := LinearEquiv.smulOfUnit u
  obtain ⟨e,pe,le,s,eq⟩ := ρ.range.exists_pow_mem_of_index_ne_zero finite S
  refine ⟨e,pe,le,s,fun P hp => ?_⟩
  obtain ⟨p,rfl⟩ := covers P hp
  have power (k : ℕ) : (S^k) p=(5^k : ℕ) • p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' S k]
      change (u.val : R m) • ((S^k) p)=_
      rw [ih,ZMod.coe_unitOfCoprime, Nat.cast_smul_eq_nsmul, pow_succ' (5:ℕ) k,mul_smul]
  rw [act,eq,power,map_nsmul]
  have split : (5:ℕ)^e=1+(5^e-1) := by
    have pos : 0<(5:ℕ)^e := by positivity
    omega
  nth_rw 1 [split]
  rw [add_smul,one_smul]

theorem annihilator_of_image_index (E : Affine ℚ)
    (m D : ℕ) (z : cocycles (X E) 1) (tors : ∀ g, (2^(m+1) : ℕ) • DescentPrincipal.inhom _ z g=0)
    (basisMap : V m →+ X E)
    (covers : ∀ P : X E, (2^(m+1) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (ρ : G →* (V m ≃ₗ[R m] V m)) (finite : ρ.range.index≠0)
    (act : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    {ι : Type*} [Fintype ι] (Q : ι → X E) (a : ι → ℕ)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(m+1) : ℕ) • Q i)=(2^(m+1) : ℕ) • Q i)
    (rel : ∀ k : G, (∀ P : X E, (2^(m+1) : ℕ) • P=0 → (X E).ρ k P=P) →
      D • DescentPrincipal.inhom _ z k=∑ i, a i • ((X E).ρ k (Q i)-Q i)) :
    ∃ e : ℕ, 0<e ∧ e≤ρ.range.index ∧ ((5^e-1)*D : ℕ) • π (X E) 1 z=0 := by
  obtain ⟨e,pos,le,s,hs⟩ := finite_scalar_of_index E m basisMap covers ρ finite act
  exact ⟨e,pos,le,coefficient_relation_at_scalar E m D _ s hs z tors Q a rat rel⟩

end DyadicDescent
#print axioms DyadicDescent.annihilator_of_image_index

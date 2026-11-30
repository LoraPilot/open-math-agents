import Mathlib.FieldTheory.Perfect
import RestrictionDescent
import QuadraticCharacter

namespace IsogenyFiber
open scoped Classical
open WeierstrassCurve.Affine ContinuousCohomology

private theorem closureGalois (K : Type*) [Field K] [CharZero K] : IsGalois K (AlgebraicClosure K) := IsGalois.mk

theorem sha_kernel_valued_zero_scaled_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (values : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ = 0 ∨
      DescentPrincipal.inhom _ z σ = Point.some 0 0 hT) : S = 0 := by
  let E := curve (-(b : ℚ)/4)
  let T : (E.baseChange (AlgebraicClosure ℚ)).Point := .some 0 0 hT
  let f : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → (E.baseChange (AlgebraicClosure ℚ)).Point :=
    fun σ => DescentPrincipal.inhom _ z σ
  have two : T+T=0 := Point.add_of_Y_eq rfl (by simp [E,curve,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,WeierstrassCurve.Affine.negY])
  have mul (g h : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : f (g*h)=f g+f h := by
    have eq := DescentPrincipal.inhom_mul z (g : Field.absoluteGaloisGroup ℚ) h
    change f (g*h) = f g + Point.map (W' := E) g.toAlgHom (f h) at eq
    rw [eq]
    congr 1
    rcases values h with h0|h0
    · change f h=0 at h0; rw [h0,map_zero]
    · change f h=T at h0; rw [h0]; simp [T,Point.map_some]
  have closed : IsClosed {g | f g=0} := by
    have : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
    exact isClosed_singleton.preimage (DescentPrincipal.continuous_inhom z)
  have : IsGalois ℚ (AlgebraicClosure ℚ) := closureGalois ℚ
  obtain ⟨r,t,hr,ht,h⟩ := QuadraticCharacter.realize T two f mul values closed
  exact sha_quadratic_kernel_scaled_of_certificate p hp b hb r hr t ht S z rep hT h

theorem sha_kernel_valued_zero_scaled (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (values : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ = 0 ∨
      DescentPrincipal.inhom _ z σ = Point.some 0 0 hT) : S = 0 := by
  exact sha_kernel_valued_zero_scaled_of_certificate p (Or.inl hp) b hb S z rep hT values

theorem sha_kernel_valued_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (values : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ = 0 ∨
      DescentPrincipal.inhom _ z σ = Point.some 0 0 hT) : S = 0 :=
  sha_kernel_valued_zero_scaled p hp b (Or.inl hb) S z rep hT values

end IsogenyFiber
#print axioms IsogenyFiber.sha_kernel_valued_zero

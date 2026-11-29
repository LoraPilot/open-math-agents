import PrincipalCocycle

namespace DyadicDescent

open TopRep ContinuousCohomology ContRepresentation
open scoped Classical

variable {G : Type} [Group G]
variable (X : TopRep.{0} ℤ G)

theorem commutator_fixes_torsion (m l : ℕ) (g s : G)
    (scalar : ∀ P : X, m • P = 0 → X.ρ s P = P + l • P) :
    ∀ P : X, m • P = 0 → X.ρ ((g*s)⁻¹*(s*g)) P = P := by
  let k := (g*s)⁻¹*(s*g)
  have prod : (g*s)*k = s*g := by unfold k; rw [mul_inv_cancel_left]
  have act (u v : G) (P : X) : X.ρ (u*v) P = X.ρ u (X.ρ v P) := by rw [map_mul]; rfl
  intro P hP
  have hg : m • X.ρ g P = 0 := by rw [← map_nsmul,hP,map_zero]
  have e : X.ρ (g*s) (X.ρ k P) = X.ρ (g*s) P := by
    rw [← act,prod,act,act,scalar _ hP,scalar _ hg,map_add,map_nsmul]
  have inv (V : X) : X.ρ (g*s)⁻¹ (X.ρ (g*s) V) = V := by rw [← act,inv_mul_cancel,map_one]; rfl
  exact (inv _).symm.trans ((congrArg (X.ρ (g*s)⁻¹) e).trans (inv _))

/-- Finite-level Sah argument. A scalar 1+l in the torsion representation forces
large cocycle values on the subgroup fixing all torsion at that level. -/
theorem scalar_forces_torsion_kernel_growth (c : G → X) (m d l : ℕ)
    (cocycle : ∀ g h, c (g*h) = c g + X.ρ g (c h))
    (tors : ∀ g, m • c g = 0)
    (s : G) (scalar : ∀ P : X, m • P = 0 → X.ρ s P = P + l • P)
    (nonprincipal : ¬ ∃ Q : X, ∀ g, l • (d • c g) = X.ρ g Q - Q) :
    ∃ g : G, d • c ((g*s)⁻¹*(s*g)) ≠ 0 := by
  by_contra! bounded
  apply nonprincipal
  refine ⟨d • c s,fun g => ?_⟩
  let k := (g*s)⁻¹*(s*g)
  have prod : (g*s)*k = s*g := by unfold k; rw [mul_inv_cancel_left]
  have hk : d • c k = 0 := bounded g
  have eq := congrArg (fun t => d • c t) prod
  simp only [cocycle,nsmul_add,← map_nsmul,hk,map_zero,add_zero] at eq
  have scalarValue : X.ρ s (d • c g) = d • c g + l • (d • c g) :=
    scalar _ (by rw [smul_comm m d,tors,smul_zero])
  rw [scalarValue] at eq
  abel_nf at eq ⊢
  linear_combination (norm := abel) -eq

/-- The growth survives subtraction of any global Kummer cocycle: Q is
a division point of a Galois-fixed point. -/
theorem growth_modulo_global_division (c : G → X) (m d l : ℕ)
    (cocycle : ∀ g h, c (g*h) = c g + X.ρ g (c h))
    (tors : ∀ g, m • c g = 0)
    (s : G) (scalar : ∀ P : X, m • P = 0 → X.ρ s P = P + l • P)
    (nonprincipal : ¬ ∃ P : X, ∀ g, l • (d • c g) = X.ρ g P - P)
    (Q : X) (fixed : ∀ g : G, X.ρ g (m • Q) = m • Q) :
    ∃ g : G, let k := (g*s)⁻¹*(s*g); d • (c k - (X.ρ k Q - Q)) ≠ 0 := by
  let f (g : G) := c g - (X.ρ g Q - Q)
  refine scalar_forces_torsion_kernel_growth X f m d l ?_ ?_ s scalar ?_
  · intro g h
    simp only [f,cocycle,map_sub,map_mul]
    change _ - (X.ρ g (X.ρ h Q) - Q) = _
    abel
  · intro g
    simp only [f,nsmul_sub,tors,← map_nsmul,fixed,sub_self]
  · rintro ⟨P,hP⟩
    apply nonprincipal
    refine ⟨P + l • (d • Q),fun g => ?_⟩
    have e := hP g
    simp only [f,nsmul_sub,← map_nsmul] at e
    rw [map_add]
    linear_combination (norm := abel) e

end DyadicDescent
#print axioms DyadicDescent.scalar_forces_torsion_kernel_growth

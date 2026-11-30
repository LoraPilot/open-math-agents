import KernelDescent

namespace IsogenyFiber
open scoped Classical Topology
open Filter WeierstrassCurve.Affine ContinuousCohomology

theorem orbit_continuous {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
    (P : (E.baseChange (AlgebraicClosure K)).Point) :
    Continuous (fun g : Field.absoluteGaloisGroup K => E.galoisRepresentation.ρ g P) := by
  let L := AlgebraicClosure K
  let : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  let : ContinuousSMul (L ≃ₐ[K] L) L :=
    (continuousSMul_iff_stabilizer_isOpen).mpr (stabilizer_isOpen_of_isIntegral (K := K))
  cases P with
  | zero => exact continuous_const
  | some x y h =>
    apply continuous_iff_continuousAt.mpr
    intro g
    have near (x : L) : ∀ᶠ s : L ≃ₐ[K] L in 𝓝 (g : L ≃ₐ[K] L), s x = g.toAlgHom x := by
      exact ((isOpen_discrete {g.toAlgHom x}).preimage
        (continuous_id.smul (continuous_const (y := x)))).mem_nhds (by rfl)
    apply Filter.EventuallyEq.continuousAt (y := E.galoisRepresentation.ρ g (.some x y h))
    filter_upwards [near x,near y] with s sx sy
    change Point.map (W' := E) s.toAlgHom (.some x y h) = Point.map (W' := E) g.toAlgHom (.some x y h)
    rw [Point.map_some,Point.map_some]
    rw [Point.some.injEq]; exact ⟨sx,sy⟩

open TopRep ContRepresentation in
theorem subtract_principal {K : Type} [Field K] (E : WeierstrassCurve.Affine K)
    (z : cocycles E.galoisRepresentation 1) (P : E.galoisRepresentation) :
    ∃ z' : cocycles E.galoisRepresentation 1, π _ 1 z' = π _ 1 z ∧
      ∀ g, DescentPrincipal.inhom _ z' g =
        DescentPrincipal.inhom _ z g - (E.galoisRepresentation.ρ g P - (P : E.galoisRepresentation)) := by
  let X := E.galoisRepresentation
  let G := Field.absoluteGaloisGroup K
  let f : C(G,X) := ⟨fun g => X.ρ g P,orbit_continuous E P⟩
  have mem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g; ext x
    change X.ρ g (X.ρ (g⁻¹*x) P) = X.ρ x P
    have h : X.ρ g (X.ρ (g⁻¹*x) P) = X.ρ (g*(g⁻¹*x)) P := by rw [map_mul X.ρ g (g⁻¹*x)]; rfl
    rwa [mul_inv_cancel_left] at h
  let b : (homogeneousCochains X).X 0 := ⟨f,mem⟩
  let c := (homogeneousCochains X).toCycles 0 1 b
  refine ⟨z-c,?_,?_⟩
  · rw [map_sub,show π E.galoisRepresentation 1 c = 0 from DescentPrincipal.homologyπ_toCycles (homogeneousCochains X) 0 b,sub_zero]
  · intro g
    unfold DescentPrincipal.inhom
    rw [map_sub]
    change _ - ((homogeneousCochains X).iCycles 1 c).1 1 g = _
    rw [DescentPrincipal.iCycles_toCycles, DescentPrincipal.d₀_apply]
    change _ - (X.ρ g P - X.ρ 1 P) = _
    simp [X]

theorem sha_isogeny_kernel_zero_scaled_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    {B : Type*} [AddCommGroup B]
    (φ : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Point →+ B)
    (surj : Function.Surjective φ)
    (ker : ∀ P, φ P = 0 → P=0 ∨ P=Point.some 0 0 hT)
    (act : Field.absoluteGaloisGroup ℚ → B → B)
    (equiv : ∀ g P, φ ((curve (-(b : ℚ)/4)).galoisRepresentation.ρ g P) = act g (φ P))
    (principal : ∃ Q : B, ∀ g, φ (DescentPrincipal.inhom _ z g) = act g Q - Q) : S=0 := by
  obtain ⟨Q,hQ⟩ := principal
  obtain ⟨P,rfl⟩ := surj Q
  obtain ⟨z',hz',h⟩ := subtract_principal _ z P
  apply sha_kernel_valued_zero_scaled_of_certificate p hp b hb S z' (hz'.trans rep) hT
  intro g
  apply ker
  erw [h,map_sub,map_sub,equiv,hQ,sub_self]

theorem sha_isogeny_kernel_zero_scaled (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    {B : Type*} [AddCommGroup B]
    (φ : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Point →+ B)
    (surj : Function.Surjective φ)
    (ker : ∀ P, φ P = 0 → P=0 ∨ P=Point.some 0 0 hT)
    (act : Field.absoluteGaloisGroup ℚ → B → B)
    (equiv : ∀ g P, φ ((curve (-(b : ℚ)/4)).galoisRepresentation.ρ g P) = act g (φ P))
    (principal : ∃ Q : B, ∀ g, φ (DescentPrincipal.inhom _ z g) = act g Q - Q) : S=0 := by
  exact sha_isogeny_kernel_zero_scaled_of_certificate p (Or.inl hp) b hb S z rep hT φ surj ker act equiv principal

theorem sha_isogeny_kernel_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    {B : Type*} [AddCommGroup B]
    (φ : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Point →+ B)
    (surj : Function.Surjective φ)
    (ker : ∀ P, φ P = 0 → P=0 ∨ P=Point.some 0 0 hT)
    (act : Field.absoluteGaloisGroup ℚ → B → B)
    (equiv : ∀ g P, φ ((curve (-(b : ℚ)/4)).galoisRepresentation.ρ g P) = act g (φ P))
    (principal : ∃ Q : B, ∀ g, φ (DescentPrincipal.inhom _ z g) = act g Q - Q) : S=0 :=
  sha_isogeny_kernel_zero_scaled p hp b (Or.inl hb) S z rep hT φ surj ker act equiv principal

end IsogenyFiber
#print axioms IsogenyFiber.sha_isogeny_kernel_zero

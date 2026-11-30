import KummerFactorEquivariance

/-! One conjugation simultaneously lifts the Galois action on every Kummer coordinate and the Sha cocycle. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem joint_galois_lift (E : Affine ℚ) (m : ℕ) {V ι : Type*}
    (b : V → X E) (inj : Function.Injective b) (A : V → V) (g : G)
    (action : ∀ v, (X E).ρ g (b v)=b (A v))
    (z : cocycles (X E) 1) (tors : ∀ k, (2^m : ℕ) • DescentPrincipal.inhom _ z k=0)
    (Q : ι → X E) (rat : ∀ i (h : G), (X E).ρ h ((2^m : ℕ) • Q i)=(2^m : ℕ) • Q i)
    (F : Additive (torsionLevelKernel E m) → ι → V) (c : Additive (torsionLevelKernel E m) → V)
    (hc : ∀ k, b (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, b (F k i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (k : Additive (torsionLevelKernel E m)) :
    ∃ l, (∀ i, F l i=A (F k i)) ∧ c l=A (c k) := by
  let l := Additive.ofMul (⟨g*k.toMul.val*g⁻¹,
    Subgroup.Normal.conj_mem inferInstance _ k.toMul.property g⟩ : torsionLevelKernel E m)
  refine ⟨l,fun i => inj ?_,inj ?_⟩
  · rw [← action,hF,hF]
    let d (s : G) := (X E).ρ s (Q i)-Q i
    apply conjugate_value E m d _ _ g k.toMul
    · intro s h; dsimp [d]; rw [map_mul,map_sub]
      change (X E).ρ s ((X E).ρ h (Q i))-Q i=_
      abel
    · intro s; dsimp [d]; rw [nsmul_sub,← map_nsmul,rat,sub_self]
  · rw [← action,hc,hc]
    exact conjugate_value E m _ (DescentPrincipal.inhom_mul z) tors g k.toMul

end DyadicDescent
#print axioms DyadicDescent.joint_galois_lift

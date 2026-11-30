import KummerImageFactor
import NormalRestrictionField

/-! Any factor of a restricted cocycle through the rational division image intertwines Galois action. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

private theorem conjugate_value (E : Affine ℚ) (m : ℕ) (c : G → X E)
    (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h)) (tors : ∀ g, (2^m : ℕ) • c g=0)
    (g : G) (k : torsionLevelKernel E m) :
    c (g*k.val*g⁻¹)=(X E).ρ g (c k.val) := by
  let j := g*k.val*g⁻¹
  have hj : j ∈ torsionLevelKernel E m := Subgroup.Normal.conj_mem inferInstance _ k.property g
  have h := congrArg c (show j*g=g*k.val by simp [j])
  rw [mul j g,mul g k.val,hj _ (tors g)] at h
  exact add_right_cancel (h.trans (add_comm _ _))

theorem kummer_factor_equivariant (E : Affine ℚ) (m : ℕ) {ι : Type*} (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^m : ℕ) • Q i)=(2^m : ℕ) • Q i)
    (c : G → X E) (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (tors : ∀ g, (2^m : ℕ) • c g=0)
    (b : (kummerTuple E m Q rat).range →* Multiplicative (X E))
    (factor : ∀ k, (b ((kummerTuple E m Q rat).rangeRestrict k)).toAdd=c k.val)
    (g : G) (y : (kummerTuple E m Q rat).range) :
    ∃ z : (kummerTuple E m Q rat).range,
      (∀ i, (z.val i).toAdd=(X E).ρ g (y.val i).toAdd) ∧
      (b z).toAdd=(X E).ρ g (b y).toAdd := by
  obtain ⟨k,hk⟩ := y.property
  have ey : (kummerTuple E m Q rat).rangeRestrict k=y := Subtype.ext hk
  let j : torsionLevelKernel E m := ⟨g*k.val*g⁻¹,Subgroup.Normal.conj_mem inferInstance _ k.property g⟩
  refine ⟨(kummerTuple E m Q rat).rangeRestrict j,fun i => ?_,?_⟩
  · rw [← ey]
    let d (s : G) := (X E).ρ s (Q i)-Q i
    apply conjugate_value E m d _ _ g k
    · intro s t; dsimp [d]; rw [map_mul,map_sub]
      change (X E).ρ s ((X E).ρ t (Q i))-Q i=_
      abel
    · intro s; dsimp [d]; rw [nsmul_sub,← map_nsmul,rat,sub_self]
  · rw [← ey,factor,factor]
    exact conjugate_value E m c mul tors g k

end DyadicDescent
#print axioms DyadicDescent.kummer_factor_equivariant

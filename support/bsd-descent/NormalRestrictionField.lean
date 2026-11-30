import RestrictionFieldDegree

/-! Conjugation preserves the zero fiber on the torsion-field subgroup. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

instance torsionLevelKernel_normal (E : Affine ℚ) (m : ℕ) : (torsionLevelKernel E m).Normal where
  conj_mem := by
    intro k hk g P hp
    have h := hk ((X E).ρ g⁻¹ P) (by rw [← map_nsmul,hp,map_zero])
    have act (a b : G) (T : X E) : (X E).ρ (a*b) T=(X E).ρ a ((X E).ρ b T) := by rw [map_mul]; rfl
    rw [act,act,h,← act,mul_inv_cancel,map_one]; rfl

theorem restriction_field_galois (E : Affine ℚ) [E.IsElliptic] (m : ℕ) (c : G → X E)
    (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h)) (tors : ∀ g, (2^m : ℕ) • c g=0)
    (f : torsionLevelKernel E m →* Multiplicative (X E)) (eq : ∀ k, (f k).toAdd=c k) :
    IsGalois ℚ (IntermediateField.fixedField (f.ker.map (torsionLevelKernel E m).subtype)) := by
  let K := torsionLevelKernel E m
  let H := f.ker.map K.subtype
  let hn : H.Normal := ⟨by
    rintro _ ⟨k,hk,rfl⟩ g
    let j := g*k.val*g⁻¹
    have hj : j ∈ K := Subgroup.Normal.conj_mem inferInstance k.val k.property g
    have zero : c k.val=0 := (eq k).symm.trans (show (f k).toAdd=0 from hk)
    have e := congrArg c (show j*g=g*k.val by simp [j])
    rw [mul j g,mul g k.val,hj _ (tors g),zero,map_zero,add_zero] at e
    have hzero : c j=0 := add_right_cancel (e.trans (zero_add _).symm)
    exact ⟨⟨j,hj⟩,show (f ⟨j,hj⟩).toAdd=0 from (eq _).trans hzero,rfl⟩⟩
  change IsGalois ℚ (IntermediateField.fixedField H)
  exact IsGalois.of_fixedField_normal_subgroup (K := ℚ) (L := AlgebraicClosure ℚ) H (hn := hn)

end DyadicDescent
#print axioms DyadicDescent.restriction_field_galois

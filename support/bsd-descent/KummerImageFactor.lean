import RationalDivisionKernel

/-! Detecting a restricted cocycle after adjoining divisions of rational generators. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

noncomputable def kummerTuple (E : Affine ℚ) (m : ℕ) {ι : Type*} (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^m : ℕ) • Q i)=(2^m : ℕ) • Q i) :
    torsionLevelKernel E m →* (ι → Multiplicative (X E)) where
  toFun k i := Multiplicative.ofAdd ((X E).ρ k.val (Q i)-Q i)
  map_one' := by funext i; change (X E).ρ 1 (Q i)-Q i=0; rw [map_one]; exact sub_self _
  map_mul' := by
    intro k l; funext i
    change (X E).ρ (k.val*l.val) (Q i)-Q i =
      ((X E).ρ k.val (Q i)-Q i)+((X E).ρ l.val (Q i)-Q i)
    have tor : (2^m : ℕ) • ((X E).ρ l.val (Q i)-Q i)=0 := by
      rw [nsmul_sub,← map_nsmul,rat,sub_self]
    have h := k.property _ tor
    rw [map_sub] at h
    rw [map_mul]; change (X E).ρ k.val ((X E).ρ l.val (Q i)) - Q i=_
    rw [← h]
    abel

theorem restriction_factors_iff (E : Affine ℚ) (m : ℕ) {ι : Type*} (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^m : ℕ) • Q i)=(2^m : ℕ) • Q i)
    (f : torsionLevelKernel E m →* Multiplicative (X E)) :
    (∀ k : torsionLevelKernel E m, (∀ i, (X E).ρ k.val (Q i)=Q i) → f k=1) ↔
    ∃ b : (kummerTuple E m Q rat).range →* Multiplicative (X E),
      ∀ k, b ((kummerTuple E m Q rat).rangeRestrict k)=f k := by
  let F := kummerTuple E m Q rat
  have ker (k) : F k=1 ↔ ∀ i, (X E).ρ k.val (Q i)=Q i := by
    constructor
    · intro h i; exact sub_eq_zero.mp (show (X E).ρ k.val (Q i)-Q i=0 from congrFun h i)
    · intro h; funext i; exact sub_eq_zero.mpr (h i)
  constructor
  · intro vanish
    let lift := QuotientGroup.lift F.ker f (fun k hk => vanish k ((ker k).mp hk))
    let e := QuotientGroup.quotientKerEquivRange F
    refine ⟨lift.comp e.symm.toMonoidHom,fun k => ?_⟩
    change lift (e.symm (e (QuotientGroup.mk k)))=f k
    rw [e.symm_apply_apply]; rfl
  · rintro ⟨b,h⟩ k hk
    have z : F.rangeRestrict k=1 := Subtype.ext ((ker k).mpr hk)
    exact (h k).symm.trans ((congrArg b z).trans b.map_one)

end DyadicDescent
#print axioms DyadicDescent.restriction_factors_iff

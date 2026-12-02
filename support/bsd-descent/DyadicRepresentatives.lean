import FiniteSelmerCocycles

/-! Torsion-valued representatives for individual finite dyadic layers. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
variable {K : Type} [Field K] [NumberField K]
open scoped Classical
private noncomputable abbrev X (E : Affine K) := E.galoisRepresentation

theorem inhom_multiple (E : Affine K) (z : cocycles (X E) 1) (m : ℕ) (g) :
    DescentPrincipal.inhom _ (m • z) g = m • DescentPrincipal.inhom _ z g := by
  unfold DescentPrincipal.inhom
  rw [map_nsmul]; rfl

theorem dyadic_representative (E : Affine K) [E.IsElliptic] (s : E.tateShafarevich) (n : ℕ)
    (hs : (2^n : ℕ) • s = 0) :
    ∃ z : cocycles (X E) 1, π _ 1 z = s.val ∧ (2^n : ℕ) • z = 0 := by
  have div (k : ℕ) (P : X E) : ∃ Q : X E, (2^k : ℕ) • Q = P := by
    induction k generalizing P with
    | zero => exact ⟨P,by simp⟩
    | succ k ih =>
      obtain ⟨V,hV⟩ := ih P
      obtain ⟨Q,hQ⟩ := geometric_half E V
      exact ⟨Q,by rw [pow_succ,mul_smul,two_nsmul,hQ,hV]⟩
  let m := 2^n
  obtain ⟨z,hz⟩ := DescentPrincipal.π_one_surjective (X E) s.val
  have cl : π (X E) 1 (m • z) = 0 := by
    rw [map_nsmul,hz]; exact congrArg Subtype.val hs
  obtain ⟨P,hP⟩ := DescentPrincipal.inhom_of_π_eq_zero _ cl
  obtain ⟨Q,hQ⟩ := div n P
  obtain ⟨w,rep,hw⟩ := IsogenyFiber.subtract_principal E z Q
  refine ⟨w,rep.trans hz,?_⟩
  have val (g) : DescentPrincipal.inhom _ (m • w) g = 0 := by
    rw [inhom_multiple,hw,nsmul_sub,nsmul_sub,← map_nsmul,← inhom_multiple E z m g,hP,← hQ]
    exact sub_self _
  apply DescentPrincipal.iCycles_injective
  rw [map_zero]
  apply Subtype.ext; ext g h
  rw [DescentPrincipal.cochain_eq,val,val,sub_self]
  rfl

end DyadicDescent
#print axioms DyadicDescent.dyadic_representative

import QuadraticTwistConjugation
import OddCoefficientEquiv

/-! The twist morphism of geometric coefficients reverses closure conjugation. -/
namespace DyadicDescent
open WeierstrassCurve Affine BSDRootTransport IsogenyFiber
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

private theorem iterated_model (E : Affine F) :
    E.baseChange (AlgebraicClosure K) = (E.baseChange K).baseChange (AlgebraicClosure K) := by
  ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
    exact IsScalarTower.algebraMap_apply F K _ _

noncomputable def closureConjugation (E : Affine F)
    (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K) :
    (E.baseChange K).galoisRepresentation →+ (E.baseChange K).galoisRepresentation :=
  let c := castPoints (iterated_model (K := K) E)
  c.toAddMonoidHom.comp ((Point.map (W' := E) j.toAlgHom).comp c.symm.toAddMonoidHom)

private theorem closureConjugation_some (E : Affine F)
    (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K) (x y : AlgebraicClosure K)
    (h : ((E.baseChange K).baseChange (AlgebraicClosure K)).Nonsingular x y) :
    ∃ h', closureConjugation E j (Point.some x y h) = Point.some (j x) (j y) h' := by
  have eq := iterated_model (K := K) E
  let c := castPoints eq
  have h₀ : (E.baseChange (AlgebraicClosure K)).Nonsingular x y := eq.symm ▸ h
  have hc : c (Point.some x y h₀) = Point.some x y h := by simp [c,cast_some]
  rw [← hc]
  change ∃ _, c (Point.map (W' := E) j.toAlgHom (c.symm (c (Point.some x y h₀)))) = _
  rw [c.symm_apply_apply,Point.map_some]
  simp [c,cast_some]
  exact eq ▸ (E.baseChange_nonsingular j.toAlgHom.injective ..).mpr h₀

theorem twist_geometric_coefficient_sign (E : Affine F) (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (d : F) (v : Kˣ) (root : (v : K)^2 = algebraMap F K d)
    [(E.baseChange K).IsElliptic] [((completedSquareTwist E d).baseChange K).IsElliptic]
    (j : AlgebraicClosure K ≃ₐ[F] AlgebraicClosure K)
    (sign : j (algebraMap K _ (v : K)) = -algebraMap K _ (v : K)) :
    let W := completedSquareTwist E d
    let C : VariableChange K := ⟨v,0,0,0⟩
    let f := vcTopRepHom (W.baseChange K) (E.baseChange K) C (twist_root_change E h₁ h₃ d v root)
    ∀ P : (E.baseChange K).galoisRepresentation,
      closureConjugation W j (f.hom P) = -f.hom (closureConjugation E j P) := by
  intro W C f P
  cases P with
  | zero =>
    change closureConjugation W j (f.hom 0) = -f.hom (closureConjugation E j 0)
    simp
  | some x y h =>
    obtain ⟨h',hf⟩ := vcTopRepHom_some _ _ C (twist_root_change E h₁ h₃ d v root) x y h
    obtain ⟨_,he⟩ := closureConjugation_some E j x y h
    obtain ⟨_,hw⟩ := closureConjugation_some W j _ _ h'
    dsimp only [f]
    rw [hf,hw,he]
    obtain ⟨_,hg⟩ := vcTopRepHom_some _ _ C (twist_root_change E h₁ h₃ d v root) (j x) (j y) _
    rw [hg]
    erw [Point.neg_some,Point.some.injEq]
    simp [C,completedSquareTwist,tx,ty,VariableChange.baseChange,VariableChange.map,
      negY,WeierstrassCurve.baseChange,WeierstrassCurve.map,sign] <;> ring

end DyadicDescent
#print axioms DyadicDescent.twist_geometric_coefficient_sign

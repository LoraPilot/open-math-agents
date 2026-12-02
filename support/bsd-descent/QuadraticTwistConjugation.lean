import NumberFieldVariableChange

/-! Quadratic twisting on a Weierstrass equation with completed square. -/
namespace DyadicDescent
open WeierstrassCurve Affine BSDRootTransport
open scoped Classical

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def completedSquareTwist (E : Affine F) (d : F) : Affine F :=
  ⟨0,d*E.a₂,0,d^2*E.a₄,d^3*E.a₆⟩

/-- Scaling by a square root identifies the two models over the splitting field. -/
theorem twist_root_change (E : Affine F) (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (d : F) (v : Kˣ) (root : (v : K)^2 = algebraMap F K d) :
    (⟨v,0,0,0⟩ : VariableChange K) • ((completedSquareTwist E d).baseChange K) =
      E.baseChange K := by
  rw [variableChange_def]
  ext <;> simp [completedSquareTwist,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    h₁,h₃,← root,Units.val_inv_eq_inv_val] <;> field_simp

/-- Conjugating the twist identification by an automorphism that negates the
chosen square root gives its negative on every point, including infinity. -/
theorem twist_point_conjugation (E : Affine F) (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (d : F) (v : Kˣ) (root : (v : K)^2 = algebraMap F K d)
    [((completedSquareTwist E d).baseChange K).IsElliptic]
    (σ : K ≃ₐ[F] K) (sign : σ (v : K) = -(v : K)) :
    let W := completedSquareTwist E d
    let C : VariableChange K := ⟨v,0,0,0⟩
    let f := vcPointMap (W.baseChange K) (E.baseChange K) C (twist_root_change E h₁ h₃ d v root)
    ∀ P : (E.baseChange K).Point, Point.map (W' := W) σ.toAlgHom (f P) =
      -f (Point.map (W' := E) σ.toAlgHom P) := by
  intro W C f P
  cases P with
  | zero =>
    change Point.map (W' := W) σ.toAlgHom (f 0) = -f (Point.map (W' := E) σ.toAlgHom 0)
    simp
  | some x y h =>
    dsimp only [f]
    rw [vcPointMap_some,Point.map_some,Point.map_some,vcPointMap_some,Point.neg_some,Point.some.injEq]
    simp [C,W,completedSquareTwist,tx,ty,negY,WeierstrassCurve.baseChange,
      WeierstrassCurve.map,sign]
    ring

/-- Over the splitting number field, the inverse scaling carries Sha
injectively to Sha of the twist, hence preserves every nonzero tower level. -/
theorem twist_sha_embedding {K : Type} [Field K] [NumberField K] [Algebra F K]
    (E : Affine F) [(E.baseChange K).IsElliptic] (h₁ : E.a₁ = 0) (h₃ : E.a₃ = 0)
    (d : F) (v : Kˣ) (root : (v : K)^2 = algebraMap F K d) :
    ∃ f : (E.baseChange K).tateShafarevich →+
      ((completedSquareTwist E d).baseChange K).tateShafarevich, Function.Injective f := by
  let C : VariableChange K := ⟨v,0,0,0⟩
  have eq : C⁻¹ • E.baseChange K = (completedSquareTwist E d).baseChange K := by
    rw [← twist_root_change E h₁ h₃ d v root]
    exact inv_smul_smul C _
  rw [← eq]
  exact sha_embedding_of_variable_change _ _

end DyadicDescent
#print axioms DyadicDescent.twist_point_conjugation
#print axioms DyadicDescent.twist_sha_embedding

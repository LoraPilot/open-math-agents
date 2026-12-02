import CubicTransferCoefficient
import InnerRestrictionClass

/-! Cubing a compatible transfer lift on first cohomology. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep

theorem transfer_lift_cube {G J : Type} [Group G] [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] (H : Subgroup G) [hn : H.Normal] (t : G) (ht : t^3 ∈ H)
    (u : H ≃* J) (φ : J →ₜ* J)
    (conj : ∀ h k : H, k.val = t⁻¹*h.val*t → u k = φ (u h))
    (X : TopRep.{0} ℤ J) (f : res φ.toMonoidHom X ⟶ X)
    {A : Type} [AddCommGroup A] [DistribMulAction G A] (b : X ≃+ A)
    (hb : ∀ h P, b (X.ρ (u h) P) = h.val • b P)
    (bf : ∀ P : X, b (f.hom P) = t • b P) :
    let T := (ContinuousCohomology.map φ f 1).hom
    ∀ x, T (T (T x)) = x := by
  intro T x
  let a : H := ⟨t^3,ht⟩
  let k (h : H) : H := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
  have hk (h : H) : u (k h) = φ (u h) := conj _ _ rfl
  have inner (g : J) : u a * φ (φ (φ g)) = g * u a := by
    obtain ⟨h,rfl⟩ := u.surjective g
    rw [←hk,←hk,←hk,←map_mul,←map_mul]
    apply congrArg u
    apply Subtype.ext
    change t^3 * (t⁻¹ * (t⁻¹ * (t⁻¹*h.val*t) * t) * t) = h.val * t^3
    group
    simp [pow_succ,mul_assoc]
  have cube (P : X) : f.hom (f.hom (f.hom P)) = X.ρ (u a) P := by
    apply b.injective
    rw [bf,bf,bf,hb]
    change t • (t • (t • b P)) = t^3 • b P
    simp [pow_succ,mul_smul]
  let f₂ := (resFunctor φ.toMonoidHom).map f ≫ f
  let f₃ := (resFunctor φ.toMonoidHom).map f₂ ≫ f
  have e₂ := ContinuousCohomology.map_comp φ φ f f 1
  have e₃ := ContinuousCohomology.map_comp (X := X) (φ.comp φ) φ f₂ f 1
  have id₃ := DescentPrincipal.inner_restriction_class X ((φ.comp φ).comp φ) f₃ (u a) inner cube x
  change (ContinuousCohomology.map ((φ.comp φ).comp φ) ((resFunctor φ.toMonoidHom).map f₂ ≫ f) 1).hom x = x at id₃
  erw [e₃,e₂] at id₃
  exact id₃

end DyadicDescent
#print axioms DyadicDescent.transfer_lift_cube

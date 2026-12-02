import CubicTransferCoefficient
import InnerRestrictionClass

/-! Squaring a compatible transfer lift on first cohomology. -/
namespace DyadicDescent
open CategoryTheory ContinuousCohomology TopRep

theorem transfer_lift_square {G J : Type} [Group G] [Group J] [TopologicalSpace J]
    [IsTopologicalGroup J] (H : Subgroup G) [hn : H.Normal] (t : G) (ht : t^2 ∈ H)
    (u : H ≃* J) (φ : J →ₜ* J)
    (conj : ∀ h k : H, k.val = t⁻¹*h.val*t → u k = φ (u h))
    (X : TopRep.{0} ℤ J) (f : res φ.toMonoidHom X ⟶ X)
    {A : Type} [AddCommGroup A] [DistribMulAction G A] (b : X ≃+ A)
    (hb : ∀ h P, b (X.ρ (u h) P) = h.val • b P)
    (bf : ∀ P : X, b (f.hom P) = t • b P) :
    let T := (ContinuousCohomology.map φ f 1).hom
    ∀ x, T (T x) = x := by
  intro T x
  let a : H := ⟨t^2,ht⟩
  let k (h : H) : H := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
  have hk (h : H) : u (k h) = φ (u h) := conj _ _ rfl
  have inner (g : J) : u a * φ (φ g) = g * u a := by
    obtain ⟨h,rfl⟩ := u.surjective g
    rw [←hk,←hk,←map_mul,←map_mul]
    apply congrArg u
    apply Subtype.ext
    change t^2 * (t⁻¹ * (t⁻¹*h.val*t) * t) = h.val * t^2
    simp [pow_two,mul_assoc]
  have square (P : X) : f.hom (f.hom P) = X.ρ (u a) P := by
    apply b.injective
    rw [bf,bf,hb]
    change t • (t • b P) = t^2 • b P
    simp [pow_succ,mul_smul]
  let f₂ := (resFunctor φ.toMonoidHom).map f ≫ f
  have eq := DescentPrincipal.inner_restriction_class X (φ.comp φ) f₂ (u a) inner square x
  change (ContinuousCohomology.map (φ.comp φ) ((resFunctor φ.toMonoidHom).map f ≫ f) 1).hom x = x at eq
  erw [ContinuousCohomology.map_comp φ φ f f 1] at eq
  exact eq

end DyadicDescent
#print axioms DyadicDescent.transfer_lift_square

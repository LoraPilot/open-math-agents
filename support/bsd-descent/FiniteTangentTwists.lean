import TangentPrimeSelmer
import TangentShaMembership
import FiniteIsogenyShaKernel

/-! Finite global squareclass candidates for regular tangent lifts of integral data. -/

namespace DyadicDescent
open NumberField IsDedekindDomain
open scoped Classical

theorem finite_regular_tangent_twists {K : Type} [Field K] [NumberField K]
    (a b r X Y Z : 𝓞 K) (base : X^2=4*b*Y^2+r*Z^2) (good : 2*b*r*Z ≠ 0) :
    {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range | ∃ c : Kˣ, QuotientGroup.mk c=q ∧
      ∀ p : HeightOneSpectrum (𝓞 K), HasRegularTangentChart (p.adicCompletion K)
        (a : K) b r X Y Z (c : K)}.Finite := by
  classical
  let S := (finite_tangent_bad_places b r Z good).toFinset
  let C := {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
    ∀ α : Kˣ, QuotientGroup.mk α=q → ∀ p : HeightOneSpectrum (𝓞 K), p ∉ S →
      IsSquare (p.valuation K (α : K))}
  letI : Finite C := OMA_Sha2.finite_KS2 K S
  apply (Set.finite_range (fun x : C => x.val)).subset
  rintro q ⟨c,rfl,localChart⟩
  refine ⟨⟨_,?_⟩,rfl⟩
  intro α eq p hp
  have np : 2*b*r*Z ∉ p.asIdeal := by simpa [S] using hp
  obtain ⟨u,w,s,h,_,_,_,cross,quad⟩ := localChart p
  have coeff (x : 𝓞 K) : algebraMap (𝓞 K) (p.adicCompletion K) x = algebraMap K _ (x : K) :=
    IsScalarTower.algebraMap_apply (𝓞 K) K _ x
  have par := even_order_of_tangent_lift p a b r X Y Z c c.ne_zero base np u 1 s h
    (Or.inr one_ne_zero) (by simpa [coeff] using cross) (by simpa [map_ofNat,coeff] using quad)
  have sq : IsSquare (p.valuation K (c : K)) := by
    rw [←p.valuationOfNeZero_eq c] at par ⊢
    exact (OMA_Sha2.isSquare_exp_iff _).mpr par
  obtain ⟨k,hk⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have ratio := congrArg Units.val hk
  rw [Units.val_div_eq_div_val] at ratio
  change ((k^2 : Kˣ) : K) = (α : K)/(c : K) at ratio
  rw [Units.val_pow_eq_pow_val] at ratio
  rw [←(eq_div_iff c.ne_zero).mp ratio,map_mul,map_pow]
  exact (IsSquare.sq _).mul sq

end DyadicDescent
#print axioms DyadicDescent.finite_regular_tangent_twists

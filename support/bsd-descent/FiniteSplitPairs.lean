import SplitTwistSupport
import FiniteIsogenyShaKernel

/-! Both labels of locally soluble split intersections lie in finite squareclass sets. -/
namespace DyadicDescent
open IsDedekindDomain NumberField
open scoped Classical WithZero

private abbrev SqClass (K : Type) [Field K] := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

private theorem finite_even_labels {K : Type} [Field K] [NumberField K] (a b : K) (nb : b ≠ 0) :
    {q : SqClass K | ∃ u : Kˣ, QuotientGroup.mk u=q ∧ ∀ p : HeightOneSpectrum (𝓞 K),
      p.valuation K a ≤ 1 → p.valuation K b=1 → Even (WithZero.log (p.valuation K (u : K)))}.Finite := by
  classical
  let supp := HeightOneSpectrum.Support (𝓞 K) (K := K)
  let S := (((HeightOneSpectrum.Support.finite (𝓞 K) a).union
    (HeightOneSpectrum.Support.finite (𝓞 K) b)).union (HeightOneSpectrum.Support.finite (𝓞 K) b⁻¹)).toFinset
  let C := {q : SqClass K // ∀ α : Kˣ, QuotientGroup.mk α=q → ∀ p : HeightOneSpectrum (𝓞 K),
    p ∉ S → IsSquare (p.valuation K (α : K))}
  let : Finite C := OMA_Sha2.finite_KS2 K S
  apply (Set.finite_range (fun x : C => x.val)).subset
  rintro q ⟨u,rfl,par⟩
  refine ⟨⟨_,fun α eq p hp => ?_⟩,rfl⟩
  have ex : p ∉ ((supp a ∪ supp b) ∪ supp b⁻¹) := by simpa [S,supp] using hp
  have ha : p.valuation K a ≤ 1 := le_of_not_gt (fun h => ex (Or.inl (Or.inl h)))
  have hb : p.valuation K b ≤ 1 := le_of_not_gt (fun h => ex (Or.inl (Or.inr h)))
  have hi : p.valuation K b⁻¹ ≤ 1 := le_of_not_gt (fun h => ex (Or.inr h))
  rw [map_inv₀] at hi
  have even := par p ha (le_antisymm hb ((inv_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr nb))).mp hi))
  have sq : IsSquare (p.valuation K (u : K)) := by
    rw [←p.valuationOfNeZero_eq u] at even ⊢
    exact (OMA_Sha2.isSquare_exp_iff _).mpr even
  obtain ⟨k,hk⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have ratio := congrArg Units.val hk
  rw [Units.val_div_eq_div_val] at ratio
  change ((k^2 : Kˣ) : K)=(α : K)/(u : K) at ratio
  rw [Units.val_pow_eq_pow_val] at ratio
  rw [←(eq_div_iff u.ne_zero).mp ratio,map_mul,map_pow]
  exact (IsSquare.sq _).mul sq

theorem finite_locally_soluble_split_pairs {K : Type} [Field K] [NumberField K]
    (a B : K) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0) :
    {q : SqClass K × SqClass K | ∃ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d)=q ∧
      ∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d}.Finite := by
  have e : a+2*B ≠ 0 := by
    intro h; apply hd
    linear_combination (a-2*B)*h
  have c : (a+2*B)*(4*B) ≠ 0 := mul_ne_zero e (mul_ne_zero (by norm_num) nb)
  apply ((finite_even_labels (-2*a) (a^2-4*B^2) hd).prod
    (finite_even_labels ((a+2*B)+4*B) ((a+2*B)*(4*B)) c)).subset
  rintro q ⟨r,d,rfl,sol⟩
  refine ⟨⟨r,rfl,fun p ha hb => ?_⟩,⟨d,rfl,fun p ha hb => even_order_of_split_twist a B r d
    r.ne_zero d.ne_zero p ha hb (sol p)⟩⟩
  apply even_valuation_of_local_descent a (B^2) r r.ne_zero p ha hb
  obtain ⟨u,v,x,y,uv,hx,hy⟩ := sol p
  exact (split_quartic_iff_two_quadrics a B r r.ne_zero).mpr
    ⟨algebraMap K _ (d : K),u,v,x,y,(map_ne_zero _).mpr d.ne_zero,uv,hx,hy⟩

end DyadicDescent
#print axioms DyadicDescent.finite_locally_soluble_split_pairs

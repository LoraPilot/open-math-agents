import ShaKernelSelmerEmbedding
import Mathlib

-- Reuses the KS2 argument from upstream proof weakBSD.R1.H2.R1.H1 at b933f027.
namespace OMA_Sha2

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open Field.absoluteGaloisGroup (mul_toAlgHom)
open FractionalIdeal (spanSingleton spanSingleton_inv spanSingleton_pow spanSingleton_mul_spanSingleton
  spanSingleton_ne_zero_iff mem_spanSingleton_self coeIdeal_ne_zero canonicalEquiv canonicalEquiv_spanSingleton mem_one_iff)
open HeightOneSpectrum (valuation_of_algebraMap valuedAdicCompletion_eq_valuation' valuation_lt_one_iff_dvd)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen adjoin_le_iff le_normalClosure
  finiteDimensional_adjoin fixingSubgroupEquiv normalClosure fixedField mem_bot)
open IsScalarTower (algebraMap_apply)
open QuotientGroup (mk_surjective map_mk mk_mul)
open Units (val_inv_eq_inv_val val_mul val_pow_eq_pow_val)
open scoped Classical Pointwise nonZeroDivisors

abbrev Kbar := AlgebraicClosure ℚ
abbrev Gℚ := Field.absoluteGaloisGroup ℚ
abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev Gal (F : Type) [Field F] := Field.absoluteGaloisGroup F
noncomputable abbrev gMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f
abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev FId (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K
lemma finite_units_mod_squares (K : Type) [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  let sq : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  obtain ⟨n, bgen, hbgen⟩ := Module.Finite.exists_fin (R := ℤ) (M := Additive (𝓞 K)ˣ)
  let f : (Fin n → ℤ) →ₗ[ℤ] Additive (𝓞 K)ˣ := Fintype.linearCombination ℤ bgen
  have hf : Function.Surjective f := by rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hbgen]
  refine Finite.of_surjective (fun b : Fin n → Bool =>
      QuotientGroup.mk (s := sq) (Additive.toMul (f fun i => if b i then 1 else 0))) fun q => ?_
  obtain ⟨u, rfl⟩ := mk_surjective q; obtain ⟨v, hv⟩ := hf (Additive.ofMul u)
  let qv : Fin n → ℤ := fun i => v i / 2; let rv : Fin n → ℤ := fun i => v i % 2
  have hv_eq : v = (2 : ℤ) • qv + rv := funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, qv, rv]; omega
  have hu : u = Additive.toMul (f qv) ^ 2 * Additive.toMul (f rv) := by
    have h1 := congrArg Additive.toMul hv.symm
    rwa [toMul_ofMul, hv_eq, map_add, map_smul, toMul_add, toMul_zsmul] at h1
  refine ⟨fun i => (rv i == 1), ?_⟩
  have hrv : (fun i => if (rv i == 1) then (1 : ℤ) else 0) = rv := funext fun i => by
    have h0 : 0 ≤ rv i := Int.emod_nonneg (v i) (by norm_num); have h2 : rv i < 2 := Int.emod_lt_of_pos (v i) (by norm_num)
    by_cases h1 : rv i = 1
    · simp [h1]
    · have h0' : rv i = 0 := by omega
      simp [h0']
  dsimp only; rw [hrv, hu, QuotientGroup.eq]
  exact ⟨Additive.toMul (f qv), by change Additive.toMul (f qv) ^ 2 = _; rw [mul_comm (Additive.toMul (f qv) ^ 2), ← mul_assoc, inv_mul_cancel, one_mul]⟩

lemma finite_count_support (K : Type) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ 0) :
    (Function.support fun w : Spec K => (Associates.mk w.asIdeal).count (Associates.mk I).factors).Finite := by
  have hmk_inj : Function.Injective (fun w : Spec K => Associates.mk w.asIdeal) := fun _ _ h => by
    rcases Associates.mk_eq_mk_iff_associated.mp h with ⟨u, hu⟩
    rw [(Ideal.isUnit_iff.mp u.isUnit).trans Ideal.one_eq_top.symm, mul_one] at hu; exact HeightOneSpectrum.ext hu
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp
    (Associates.factors_eq_top_iff_zero.not.mpr (Associates.mk_ne_zero.mpr hI))
  refine ((s.map Subtype.val).toFinset.finite_toSet.preimage hmk_inj.injOn).subset fun w hw => ?_
  simp only [Function.mem_support, ne_eq, ← hs] at hw
  simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨_, Multiset.count_ne_zero.mp (by rwa [← Associates.count_some w.associates_irreducible]), rfl⟩

lemma isSquare_exp_iff (m : ℤ) : IsSquare (WithZero.exp m : WithZero (Multiplicative ℤ)) ↔ Even m := by
  constructor
  · rintro ⟨u, hu⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · simp at hu
    · obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hu0
      exact ⟨Multiplicative.toAdd a, by simpa [toAdd_mul] using congrArg Multiplicative.toAdd (WithZero.coe_injective hu)⟩
  · rintro ⟨k, rfl⟩; exact ⟨WithZero.exp k, (WithZero.exp_add k k).symm⟩

lemma finite_KS2 (K : Type) [Field K] [NumberField K] (S : Finset (Spec K)) :
    Finite {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
      ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))} := by
  let sqK : Subgroup Kˣ := (powMonoidHom 2 : Kˣ →* Kˣ).range
  let KS2 := {q : Kˣ ⧸ sqK // ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))}
  let p : Spec K → FId K := fun w => w.asIdeal
  have hp0 : ∀ w : Spec K, p w ≠ 0 := fun w => coeIdeal_ne_zero.mpr w.ne_bot
  have hrep : ∀ α : Kˣ, ∃ (I : (FId K)ˣ) (r : S → Fin 2),
      (∀ w : Spec K, w ∉ S → IsSquare (w.valuation K (α : K))) →
      spanSingleton (𝓞 K)⁰ (α : K) = (I : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((r w : ℕ) : ℤ) := fun α => by
    obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ (α : K); dsimp only at hnd
    have hn : n ≠ 0 := fun h0 => α.ne_zero (hnd.symm.trans (by rw [h0, IsLocalization.mk'_zero]))
    have hd : (d : 𝓞 K) ≠ 0 := nonZeroDivisors.ne_zero d.2
    let e : Spec K → ℤ := fun w =>
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {n} : Ideal (𝓞 K))).factors : ℤ) -
      ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(d : 𝓞 K)} : Ideal (𝓞 K))).factors : ℤ)
    have hfin_e : (Function.mulSupport fun w : Spec K => p w ^ e w).Finite :=
      ((finite_count_support K (Ideal.span {n}) (by simp [hn])).union
        (finite_count_support K (Ideal.span {(d : 𝓞 K)}) (by simp [hd]))).subset fun w hw => by
          by_contra hnot; simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
          have he0 : e w = 0 := by dsimp [e]; rw [hnot.1, hnot.2, sub_self]
          exact hw (by dsimp only; rw [he0]; simp)
    let T : Finset (Spec K) := hfin_e.toFinset ∪ S
    let I0 : FId K := ∏ w ∈ T, p w ^ (e w / 2)
    have hI0_ne : I0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w)
    let r : S → Fin 2 := fun w => ⟨(e w.1 % 2).toNat, by
      have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (e w.1) (by norm_num : (0 : ℤ) < 2); omega⟩
    refine ⟨Units.mk0 I0 hI0_ne, r, fun heven => ?_⟩
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction (K := K) hn d
    rw [hnd] at hfac; rw [← hfac]
    have hrem : ∀ w : Spec K, w ∉ S → e w % 2 = 0 := fun w hw => by
      have hsq := heven w hw
      rw [← hnd, HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
        div_eq_mul_inv, ← WithZero.exp_neg, ← WithZero.exp_add, isSquare_exp_iff] at hsq
      obtain ⟨k, hk⟩ := hsq; dsimp [e]; omega
    change (∏ᶠ w : Spec K, p w ^ e w) = I0 ^ 2 * _
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_left S (hfin_e.mem_toFinset.mpr hw))),
      show (∏ w ∈ T, p w ^ e w) = (∏ w ∈ T, (p w ^ (e w / 2)) ^ (2 : ℕ)) * ∏ w ∈ T, p w ^ (e w % 2) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun w _ => by rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hp0 w)]; congr 1; omega,
      Finset.prod_pow]
    congr 1
    rw [← Finset.prod_subset Finset.subset_union_right (fun w _ hw => by simp [hrem w hw]), ← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun w _ => by
      congr 1; have := Int.emod_nonneg (e w.1) (by norm_num : (2 : ℤ) ≠ 0); change e w.1 % 2 = ((e w.1 % 2).toNat : ℤ); omega
  let pick := fun q : KS2 => choose (mk_surjective q.1)
  have hpick : ∀ q : KS2, QuotientGroup.mk (pick q) = q.1 := fun q => choose_spec (mk_surjective q.1)
  let Iof := fun q : KS2 => choose (hrep (pick q))
  let rof := fun q : KS2 => choose (choose_spec (hrep (pick q)))
  have hfac_of : ∀ q : KS2, spanSingleton (𝓞 K)⁰ ((pick q : Kˣ) : K) = (Iof q : FId K) ^ 2 * ∏ w : S, p w.1 ^ ((rof q w : ℕ) : ℤ) :=
    fun q => choose_spec (choose_spec (hrep (pick q))) (q.2 (pick q) (hpick q))
  let Φ : KS2 → (S → Fin 2) × ClassGroup (𝓞 K) := fun q => (rof q, ClassGroup.mk K (Iof q))
  have hfib : ∀ y, Finite {q : KS2 // Φ q = y} := fun y => by
    by_cases hne : Nonempty {q : KS2 // Φ q = y}
    · obtain ⟨⟨q₀, hq₀⟩⟩ := hne
      let sqO : Subgroup (𝓞 K)ˣ := (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
      have : Finite ((𝓞 K)ˣ ⧸ sqO) := finite_units_mod_squares K
      let mapO : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK :=
        QuotientGroup.map sqO sqK (Units.map (algebraMap (𝓞 K) K).toMonoidHom) fun _ ⟨u, hu⟩ =>
          ⟨Units.map (algebraMap (𝓞 K) K).toMonoidHom u, by rw [← hu]; simp [powMonoidHom]⟩
      let ψ : ((𝓞 K)ˣ ⧸ sqO) → Kˣ ⧸ sqK := fun u => q₀.1 * mapO u
      have hsub : ∀ q : {q : KS2 // Φ q = y}, q.1.1 ∈ Set.range ψ := fun ⟨q, hq⟩ => by
        have hreq : rof q = rof q₀ := congrArg Prod.fst (hq.trans hq₀.symm)
        have hceq : ClassGroup.mk K (Iof q) = ClassGroup.mk K (Iof q₀) := congrArg Prod.snd (hq.trans hq₀.symm)
        have hquot_one : ClassGroup.mk K (Iof q * (Iof q₀)⁻¹) = 1 := by rw [map_mul, map_inv, hceq, mul_inv_cancel]
        rw [ClassGroup.mk_def] at hquot_one
        change QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K))).range _ = 1 at hquot_one
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, MonoidHom.mem_range] at hquot_one
        obtain ⟨β', hβ'⟩ := hquot_one
        let eK : K ≃+* FractionRing (𝓞 K) := (IsLocalization.algEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K))).toRingEquiv
        let β : Kˣ := Units.map eK.symm.toMonoidHom β'
        have hβ : ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) = spanSingleton (𝓞 K)⁰ (β : K) := by
          let cEq := canonicalEquiv (𝓞 K)⁰ K (FractionRing (𝓞 K)); apply cEq.injective
          rw [canonicalEquiv_spanSingleton]
          have h1 : spanSingleton (𝓞 K)⁰ (β' : FractionRing (𝓞 K)) = cEq ((Iof q * (Iof q₀)⁻¹ : (FId K)ˣ) : FId K) := by
            simpa [coe_toPrincipalIdeal] using congrArg Units.val hβ'
          rw [← h1]; congr 1; exact (eK.apply_symm_apply _).symm
        let uK : Kˣ := pick q * (pick q₀)⁻¹ * (β ^ 2)⁻¹
        have hspan1 : spanSingleton (𝓞 K)⁰ (uK : K) = 1 := by
          have hJ_ne : (∏ w : S, p w.1 ^ ((rof q₀ w : ℕ) : ℤ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun w _ => zpow_ne_zero _ (hp0 w.1)
          have hdiv : spanSingleton (𝓞 K)⁰ ((pick q * (pick q₀)⁻¹ : Kˣ) : K) = spanSingleton (𝓞 K)⁰ ((β : K) ^ 2) := by
            rw [← spanSingleton_pow, ← hβ, val_mul, val_inv_eq_inv_val, ← spanSingleton_mul_spanSingleton,
              ← spanSingleton_inv, hfac_of q, hreq, hfac_of q₀, mul_inv, mul_assoc, mul_left_comm (∏ w : S, _),
              ← mul_assoc, mul_inv_cancel₀ hJ_ne, mul_one, val_mul, val_inv_eq_inv_val, mul_pow, inv_pow]
          rw [show (uK : K) = ((pick q * (pick q₀)⁻¹ : Kˣ) : K) * (((β : K) ^ 2)⁻¹) by simp [uK],
            ← spanSingleton_mul_spanSingleton, ← spanSingleton_inv, hdiv,
            mul_inv_cancel₀ (spanSingleton_ne_zero_iff.mpr (pow_ne_zero 2 β.ne_zero))]
        have hmem1 : ∀ x : Kˣ, spanSingleton (𝓞 K)⁰ (x : K) = 1 → ∃ u : 𝓞 K, algebraMap (𝓞 K) K u = (x : K) := fun x hx =>
          (mem_one_iff (𝓞 K)⁰).mp (hx ▸ mem_spanSingleton_self (𝓞 K)⁰ (x : K))
        obtain ⟨uO, huO⟩ := hmem1 uK hspan1
        obtain ⟨vO, hvO⟩ := hmem1 uK⁻¹ (by rw [val_inv_eq_inv_val, ← spanSingleton_inv, hspan1, inv_one])
        have huv : uO * vO = 1 := IsFractionRing.injective (𝓞 K) K <| by
          rw [map_mul, map_one, huO, hvO, val_inv_eq_inv_val, mul_inv_cancel₀ uK.ne_zero]
        refine ⟨QuotientGroup.mk ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩, ?_⟩
        dsimp only [ψ, mapO]; rw [← hpick q₀, ← hpick q, map_mk, ← mk_mul, QuotientGroup.eq]
        refine ⟨β, Units.ext ?_⟩; change (β : K) ^ 2 = _
        have hu_eq : (Units.map (algebraMap (𝓞 K) K).toMonoidHom ⟨uO, vO, huv, mul_comm uO vO ▸ huv⟩ : K) = (uK : K) := huO
        simp only [val_mul, val_inv_eq_inv_val, hu_eq, uK, val_pow_eq_pow_val]; field_simp [β.ne_zero, (pick q₀).ne_zero]
      have : Finite (Set.range ψ) := Set.finite_range ψ
      exact Finite.of_injective (fun q : {q : KS2 // Φ q = y} => (⟨q.1.1, hsub q⟩ : Set.range ψ))
        fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Set.range ψ => x.1) h))
    · rw [not_nonempty_iff] at hne; exact inferInstance
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv Φ)

end OMA_Sha2

namespace DyadicDescent
open CategoryTheory WeierstrassCurve.Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical Valued
/-- A change of squareclass representative preserves the quartic local condition
at the same place, even when its valuation changes by a nonzero even integer. -/
theorem quartic_of_equal_squareclass {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b : K) (r s : Kˣ)
    (eq : (QuotientGroup.mk r : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range) = QuotientGroup.mk s) :
    LocallySolubleQuartic V a b (r : K) ↔ LocallySolubleQuartic V a b (s : K) := by
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have ratio := congrArg Units.val hu
  rw [Units.val_div_eq_div_val] at ratio
  change ((u^2 : Kˣ) : K) = (r : K)/(s : K) at ratio
  rw [Units.val_pow_eq_pow_val] at ratio
  have rep : (r : K) = (s : K)*(u : K)^2 :=
    ((eq_div_iff s.ne_zero).mp ratio).symm.trans (mul_comm _ _)
  rw [rep]
  exact locallySolubleQuartic_mul_square a b (s : K) (u : K) u.ne_zero



open NumberField IsDedekindDomain
theorem finite_forward_sha_kernel {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    Finite (descentShaHom a b hb hd).ker := by
  classical
  let Δ := a^2-4*b
  let supp := HeightOneSpectrum.Support (𝓞 K) (K := K)
  let S := (supp (-2*a) ∪ supp Δ) ∪ supp Δ⁻¹
  have hS : S.Finite :=
     ((HeightOneSpectrum.Support.finite _ _).union
      (HeightOneSpectrum.Support.finite _ _)).union (HeightOneSpectrum.Support.finite _ _)
  obtain ⟨r,loc,test⟩ := sha_kernel_quartic_labels a b hb hd
  let u := fun s => Units.mk0 (r s) (loc s).1
  have inj := quartic_label_injective a b u test
  let C := {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range //
    ∀ α : Kˣ, QuotientGroup.mk α = q → ∀ v : HeightOneSpectrum (𝓞 K), v ∉ hS.toFinset →
      IsSquare (v.valuation K (α : K))}
  letI : Finite C := OMA_Sha2.finite_KS2 K hS.toFinset
  apply Finite.of_injective (fun s : (descentShaHom a b hb hd).ker =>
    (⟨QuotientGroup.mk (u s), ?_⟩ : C)) (fun _ _ eq => inj (congrArg Subtype.val eq))
  intro α hα p hp'
  have hp : p ∉ S := by simpa using hp'
  have sol := (quartic_of_equal_squareclass (V := p.adicCompletion K) a b α (u s) hα).mpr ((loc s).2.2 p)
  have bound {x : K} (h : p ∉ supp x) : p.valuation K x ≤ 1 := le_of_not_gt h
  have ha := bound (x := -2*a) (fun h => hp (Or.inl (Or.inl h)))
  have hΔ := bound (x := Δ) (fun h => hp (Or.inl (Or.inr h)))
  have hi := bound (x := Δ⁻¹) (fun h => hp (Or.inr h))
  rw [map_inv₀] at hi
  have pos : 0 < p.valuation K Δ := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hd)
  have parity := even_valuation_of_local_descent a b (α : K) α.ne_zero p ha
    (le_antisymm hΔ ((inv_le_one₀ pos).mp hi)) sol
  rw [←p.valuationOfNeZero_eq α] at parity ⊢
  exact (OMA_Sha2.isSquare_exp_iff _).mpr parity

end DyadicDescent
#print axioms DyadicDescent.finite_forward_sha_kernel

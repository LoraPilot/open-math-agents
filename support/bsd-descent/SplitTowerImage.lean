import DyadicKummerMatch
import TowerRestrictionImage

/-! A single corrected cocycle with a large global image and zero local
restriction at the dyadic place. The level shift absorbs the local multiplier. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch NumberField IsDedekindDomain
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem split_tower_selmer_image (E : Affine ℚ) [E.IsElliptic] (scalar : HasScalar17 E)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T)
    (v : HeightOneSpectrum (𝓞 ℚ)) (U : AddSubgroup (E.baseChange (v.adicCompletion ℚ)).Point)
    [U.FiniteIndex] (chart : U ≃+ ℤ_[2]) (P : X E) (R : (E.baseChange (v.adicCompletion ℚ)).Point)
    (inf : addOrderOf R=0) (glob : ∀ g, (X E).ρ g P=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ))
    (base : Affine.Point.map j P=Affine.Point.map (IsScalarTower.toAlgHom ℚ _ _) R)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0) (step : ∀ n, 2 • s (n+1)=s n) :
    ∃ r : ℕ, ∀ n, ∃ d : OMA.S_wp_birch_and_swinnerton_dyer_conjecture.locallyTrivialCocycles E,
      let c : G → X E := d.val
      Continuous c ∧ (∀ g h, c (g*h)=c g+(X E).ρ g (c h)) ∧
      (∀ g, (2^(n+r+1) : ℕ) • c g=0) ∧
      (∀ (τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ] _)
          (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), (∀ x, τ (j x)=j (σ x)) →
        (∀ T : X E, (2^(n+r+1) : ℕ) • T=0 → (X E).ρ σ T=T) → c σ=0) ∧
      ∀ T : X E, (2^(n+1) : ℕ) • T=0 → ∃ k : G,
        (∀ m (A : X E), (2^(m+1) : ℕ) • A=0 → (X E).ρ k A=A) ∧ c k=T := by
  obtain ⟨D,nd,matchD⟩ := match_dyadic_decomposition E _ U chart P R inf glob j base
  obtain ⟨a,u,⟨b,hb⟩,hD⟩ := Nat.exists_eq_two_pow_mul_odd nd
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s bot step
  let f (i : ℕ) := DescentPrincipal.inhom _ (z i)
  have down (i : ℕ) (g : G) : (2^i : ℕ) • f i g=f 0 g := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,mul_smul,show (2:ℕ) • f (i+1) g=f i g from compat i g,ih]
  refine ⟨4+a,fun n => ?_⟩
  let m := n+(4+a)
  let d := ShaBridge.toCocycle E (z m) (by change ContinuousCohomology.π _ 1 (z m) ∈ _; rw [rep]; exact (s m).property)
  obtain ⟨Q,hQ,localEq⟩ := matchD m d (tors m) (d.property.2.2.2 v)
  let c (g : G) := D • f m g-((X E).ρ g Q-Q)
  have cross (g h : G) : D • f m (g*h)=D • f m g+(X E).ρ g (D • f m h) := by
    rw [show f m (g*h)=_ from DescentPrincipal.inhom_mul (z m) g h,nsmul_add,map_nsmul]
  have killed (g : G) : (2^(m+1) : ℕ) • (D • f m g)=0 := by rw [smul_comm,show (2^(m+1) : ℕ) • f m g=0 from tors m g,smul_zero]
  obtain ⟨w,hwClass,hw⟩ := IsogenyFiber.subtract_principal E (D • z m) Q
  have hwSha : ContinuousCohomology.π _ 1 w ∈ E.tateShafarevich := by
    rw [hwClass,map_nsmul,rep]
    exact E.tateShafarevich.nsmul_mem (s m).property D
  let W := ShaBridge.toCocycle E w hwSha
  have eq : (W.val : G → X E)=c := by
    funext g
    change DescentPrincipal.inhom _ w g=_
    rw [hw,inhom_multiple]
  refine ⟨W,?_⟩
  dsimp only
  rw [eq]
  refine ⟨?_,?_,?_,fun τ σ e t => sub_eq_zero.mpr (localEq τ σ e t),?_⟩
  · exact eq ▸ DescentPrincipal.continuous_inhom w
  · intro g h
    simp only [c,cross,map_sub,map_mul]
    change _ - ((X E).ρ g ((X E).ρ h Q)-Q)=_
    abel
  · intro g; unfold c; rw [nsmul_sub,killed,nsmul_sub,← map_nsmul,hQ,sub_self,sub_zero]
  · apply corrected_full_torsion_image_at E scalar trans n (4+a) _ cross killed _ Q hQ
    rintro ⟨B,hB⟩
    apply nz
    apply Subtype.ext
    refine (rep 0).symm.trans (DescentPrincipal.π_eq_zero_of_inhom _ B (fun g => ?_))
    have ar : 16*(2^n*D)=u*2^m := by rw [hD]; dsimp [m]; simp only [pow_add]; ring
    have hu : u • f 0 g=f 0 g := by
      rw [hb,add_smul,one_smul,mul_comm 2 b,mul_smul,show (2:ℕ) • f 0 g=0 from tors 0 g,smul_zero,zero_add]
    have h := hB g
    rw [← mul_smul,← mul_smul,mul_assoc,ar,mul_smul,down,hu] at h
    exact h

theorem split_tower_image (E : Affine ℚ) [E.IsElliptic] (scalar : HasScalar17 E)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T)
    (v : HeightOneSpectrum (𝓞 ℚ)) (U : AddSubgroup (E.baseChange (v.adicCompletion ℚ)).Point)
    [U.FiniteIndex] (chart : U ≃+ ℤ_[2]) (P : X E) (R : (E.baseChange (v.adicCompletion ℚ)).Point)
    (inf : addOrderOf R=0) (glob : ∀ g, (X E).ρ g P=P)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ))
    (base : Affine.Point.map j P=Affine.Point.map (IsScalarTower.toAlgHom ℚ _ _) R)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0) (step : ∀ n, 2 • s (n+1)=s n) :
    ∃ r : ℕ, ∀ n, ∃ c : G → X E,
      Continuous c ∧ (∀ g h, c (g*h)=c g+(X E).ρ g (c h)) ∧
      (∀ g, (2^(n+r+1) : ℕ) • c g=0) ∧
      (∀ (τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ] _)
          (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), (∀ x, τ (j x)=j (σ x)) →
        (∀ T : X E, (2^(n+r+1) : ℕ) • T=0 → (X E).ρ σ T=T) → c σ=0) ∧
      ∀ T : X E, (2^(n+1) : ℕ) • T=0 → ∃ k : G,
        (∀ m (A : X E), (2^(m+1) : ℕ) • A=0 → (X E).ρ k A=A) ∧ c k=T := by
  obtain ⟨r,h⟩ := split_tower_selmer_image E scalar trans v U chart P R inf glob j base s nz bot step
  exact ⟨r,fun n => by obtain ⟨d,hd⟩ := h n; exact ⟨d.val,hd⟩⟩

end DyadicDescent
#print axioms DyadicDescent.split_tower_image

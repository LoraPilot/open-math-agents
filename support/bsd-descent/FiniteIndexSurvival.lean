import ScalarDepthBound
import KummerImageIndex

/-! Registered tower survival with all scalar losses bounded by finite-level indices. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev V (j : ℕ) := ZMod (2^(j+4)) × ZMod (2^(j+4))

theorem survival_without_scalar17 (E : Affine ℚ)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (j B : ℕ)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (basisMap : V j →+ X E) (inj : Function.Injective basisMap)
    (covers : ∀ P : X E, (2^(j+4) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (H : AddSubgroup (ι → V j))
    (F : Additive (torsionLevelKernel E (j+4)) →+ H) (onto : Function.Surjective F)
    (c : Additive (torsionLevelKernel E (j+4)) →+ V j)
    (hc : ∀ k, basisMap (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, basisMap ((F k).val i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (ρ : G →* (V j ≃ₗ[ZMod (2^(j+4))] V j))
    (action : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    (finite : ρ.range.index≠0) (joint : H.index≠0) (pos : 0<B)
    (small : 4*ρ.range.index*(ρ.range.index^2*H.index*B) < 2^(j+4)) :
    ∃ k : torsionLevelKernel E (j+4), (∀ i, (X E).ρ k.val (Q i)=Q i) ∧
      B • DescentPrincipal.inhom _ z k.val≠0 := by
  obtain ⟨t,pt,ht,u,v,hu,hv⟩ := transvections_of_image_index _ ρ finite
  by_contra! bounded
  obtain ⟨a,ha⟩ := bounded_kernel_coefficients (t : ZMod (2^(j+4))) H.index B H H.nsmul_index_mem F onto c (by
    intro k hk
    apply inj
    rw [map_nsmul,hc,map_zero]
    apply bounded k.toMul
    intro i
    apply sub_eq_zero.mp
    rw [← hF k i,hk]
    exact basisMap.map_zero)
    (joint_galois_lift E (j+4) basisMap inj _ u (fun p => (action u p).trans (congrArg basisMap (hu p)))
      z tors Q rat (fun k => (F k).val) c hc hF)
    (joint_galois_lift E (j+4) basisMap inj _ v (fun p => (action v p).trans (congrArg basisMap (hv p)))
      z tors Q rat (fun k => (F k).val) c hc hF)
  have low := tower_relation_index_bound E s nz bot step (j+3) (t*H.index*B)
    (by positivity) z rep tors basisMap covers ρ finite action Q
    (fun i => ((t : ZMod (2^(j+4)))*a i).val) rat (by
      intro g hg
      let k := Additive.ofMul (⟨g,hg⟩ : torsionLevelKernel E (j+4))
      have lift (i : ι) : ((t : ZMod (2^(j+4)))*a i) • (F k).val i =
          ((t : ZMod (2^(j+4)))*a i).val • (F k).val i := by
        rw [← Nat.cast_smul_eq_nsmul (R := ZMod (2^(j+4))),ZMod.natCast_zmod_val]
      have eq := congrArg basisMap (ha k)
      simp only [Nat.cast_smul_eq_nsmul,map_nsmul,hc,lift,map_sum,hF] at eq
      simpa only [mul_smul] using! eq)
  have cmp := Nat.mul_le_mul_left (4*ρ.range.index) (Nat.mul_le_mul_right B (Nat.mul_le_mul_right H.index ht))
  exact (not_lt_of_ge (low.trans cmp)) small

end DyadicDescent
#print axioms DyadicDescent.survival_without_scalar17

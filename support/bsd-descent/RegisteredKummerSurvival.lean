import BoundedKummerImage
import TowerCoefficientDepth
import JointGaloisLift

/-! Transfer a coordinate calculation on the actual torsion kernel back to a registered Sha tower. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev V (j : ℕ) := ZMod (2^(j+4)) × ZMod (2^(j+4))

theorem registered_kummer_survival (E : Affine ℚ) (scalar : HasScalar17 E)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (j t d B : ℕ)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (basisMap : V j →+ X E) (inj : Function.Injective basisMap)
    (H : AddSubgroup (ι → V j)) (depth : ∀ P : ι → V j, d • P ∈ H)
    (F : Additive (torsionLevelKernel E (j+4)) →+ H) (onto : Function.Surjective F)
    (c : Additive (torsionLevelKernel E (j+4)) →+ V j)
    (hc : ∀ k, basisMap (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, basisMap ((F k).val i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (upper : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1+t*((F k).val i).2,((F k).val i).2)) ∧
      c l=((c k).1+t*(c k).2,(c k).2))
    (lower : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1,((F k).val i).2+t*((F k).val i).1)) ∧
      c l=((c k).1,(c k).2+t*(c k).1))
    (small : ¬ 2^j ∣ t*d*B) :
    ∃ k : torsionLevelKernel E (j+4), (∀ i, (X E).ρ k.val (Q i)=Q i) ∧
      B • DescentPrincipal.inhom _ z k.val≠0 := by
  obtain ⟨k,hk,nonzero⟩ := surviving_value_of_coefficient_depth t d B j H depth F onto c upper lower (by
    intro D a rel
    apply tower_coefficient_depth E scalar s nz bot step j D z rep tors Q (fun i => (a i).val) rat
    intro g hg
    let k := Additive.ofMul (⟨g,hg⟩ : torsionLevelKernel E (j+4))
    have lift (i : ι) : a i • (F k).val i = (a i).val • (F k).val i := by
      rw [← Nat.cast_smul_eq_nsmul (R := ZMod (2^(j+4))),ZMod.natCast_zmod_val]
    have eq := congrArg basisMap (rel k)
    simp only [map_nsmul,hc,lift,map_sum,hF] at eq
    exact eq) small
  refine ⟨k.toMul,fun i => sub_eq_zero.mp ?_,fun h => nonzero (inj ?_)⟩
  · rw [← hF k i,hk]; exact basisMap.map_zero
  · rw [map_nsmul,hc,h,map_zero]

theorem survival_of_galois_transvections (E : Affine ℚ) (scalar : HasScalar17 E)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (j t d B : ℕ)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (basisMap : V j →+ X E) (inj : Function.Injective basisMap)
    (H : AddSubgroup (ι → V j)) (depth : ∀ P : ι → V j, d • P ∈ H)
    (F : Additive (torsionLevelKernel E (j+4)) →+ H) (onto : Function.Surjective F)
    (c : Additive (torsionLevelKernel E (j+4)) →+ V j)
    (hc : ∀ k, basisMap (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, basisMap ((F k).val i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (u v : G)
    (upper : ∀ p : V j, (X E).ρ u (basisMap p)=basisMap (p.1+t*p.2,p.2))
    (lower : ∀ p : V j, (X E).ρ v (basisMap p)=basisMap (p.1,p.2+t*p.1))
    (small : ¬ 2^j ∣ t*d*B) :
    ∃ k : torsionLevelKernel E (j+4), (∀ i, (X E).ρ k.val (Q i)=Q i) ∧
      B • DescentPrincipal.inhom _ z k.val≠0 := by
  apply registered_kummer_survival E scalar s nz bot step j t d B z rep tors Q rat basisMap inj H depth F onto c hc hF _ _ small
  · exact joint_galois_lift E (j+4) basisMap inj (fun p => (p.1+t*p.2,p.2)) u upper z tors Q rat
      (fun k => (F k).val) c hc hF
  · exact joint_galois_lift E (j+4) basisMap inj (fun p => (p.1,p.2+t*p.1)) v lower z tors Q rat
      (fun k => (F k).val) c hc hF

end DyadicDescent
#print axioms DyadicDescent.survival_of_galois_transvections

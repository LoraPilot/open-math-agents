import JointActionRing
import RegisteredKummerSurvival

/-! Descent using matrix depth in the generated Galois ring. Lombardo–Tronto,
Theorem 5.8, gives depth 4 without CM and 3 with CM at the prime 2. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev R (j : ℕ) := ZMod (2^(j+4))
private abbrev V (j : ℕ) := R j × R j

theorem survival_of_galois_image_ring (E : Affine ℚ) (scalar : HasScalar17 E)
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
    (ρ : G → Module.End (R j) (V j))
    (action : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    (matrixDepth : ∀ A : Module.End (R j) (V j), t • A ∈ Subring.closure (Set.range ρ))
    (small : ¬ 2^j ∣ t*d*B) :
    ∃ k : torsionLevelKernel E (j+4), (∀ i, (X E).ρ k.val (Q i)=Q i) ∧
      B • DescentPrincipal.inhom _ z k.val≠0 := by
  apply registered_kummer_survival E scalar s nz bot step j t d B z rep tors Q rat basisMap inj H depth F onto c hc hF _ _ small
  all_goals
    let x := LinearMap.fst (R j) (R j) (R j)
    let y := LinearMap.snd (R j) (R j) (R j)
  · let U := y.prod (0 : V j →ₗ[R j] R j)
    have act (p : V j) : ((1 : Module.End (R j) (V j)) + t • U) p = (p.1+t*p.2,p.2) := by
      ext <;> simp [U,y,nsmul_eq_mul]
    intro k
    obtain ⟨l, hF', hc'⟩ := joint_galois_ring_lift E (j+4) basisMap inj ρ action z tors Q rat
      (H.subtype.comp F) c hc hF (Subring.add_mem _ (Subring.one_mem _) (matrixDepth U)) k
    exact ⟨l, fun i => (hF' i).trans (act _), hc'.trans (act _)⟩
  · let L := (0 : V j →ₗ[R j] R j).prod x
    have act (p : V j) : ((1 : Module.End (R j) (V j)) + t • L) p = (p.1,p.2+t*p.1) := by
      ext <;> simp [L,x,nsmul_eq_mul]
    intro k
    obtain ⟨l, hF', hc'⟩ := joint_galois_ring_lift E (j+4) basisMap inj ρ action z tors Q rat
      (H.subtype.comp F) c hc hF (Subring.add_mem _ (Subring.one_mem _) (matrixDepth L)) k
    exact ⟨l, fun i => (hF' i).trans (act _), hc'.trans (act _)⟩

end DyadicDescent
#print axioms DyadicDescent.survival_of_galois_image_ring

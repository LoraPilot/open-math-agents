import RelativeTowerDegree
import UniformCharacterRestriction

/-! Degree obstruction for higher isogeny images after the first lift splits. -/
namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve CategoryTheory

theorem isogeny_tower_splitting_degree {K L : Type} [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich) (nz : S 0 ≠ 0)
    (ker : descentShaHom a b hb hd (S 0) = 0) (step : ∀ i, 2 • S (i+1) = S i)
    (n : ℕ) (kill : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 1).hom (descentShaHom a b hb hd (S (n+1))).val = 0) :
    2^(n+1) ∣ Module.finrank K L := by
  let f := descentShaHom a b hb hd
  let T := fun i : ℕ => f (S (i+1))
  apply relative_tower_splitting_degree _ T _ _ _ n kill
  · intro h
    apply nz
    rw [←step 0,←descent_dual_after_forward a b hb hd]
    change descentDualShaHom a b hb hd (T 0) = 0
    rw [h,map_zero]
  · change 2 • f (S (0+1)) = 0
    rw [←map_nsmul,step,ker]
  · intro i
    change 2 • f (S ((i+1)+1)) = f (S (i+1))
    rw [←map_nsmul,step]

end DyadicDescent
#print axioms DyadicDescent.isogeny_tower_splitting_degree

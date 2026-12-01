import RelativeRestrictionDegree
import TowerSplitting

/-! Splitting degrees of successive Sha tower levels over a number field. -/

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve CategoryTheory

theorem relative_tower_splitting_degree {K L : Type} [Field K] [Field L] [NumberField K]
    [Algebra K L] [FiniteDimensional K L] (E : Affine K) (S : ℕ → E.tateShafarevich)
    (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i) (n : ℕ)
    (kill : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 1).hom (S n).val = 0) : 2 ^ (n+1) ∣ Module.finrank K L := by
  obtain ⟨z,hz⟩ := DescentPrincipal.π_one_surjective E.galoisRepresentation (S n).val
  rw [←hz] at kill
  have ann := relative_degree_kills_restriction E z kill
  rw [hz] at ann
  rw [←TowerSplitting.level_order S nz bot step n,addOrderOf_dvd_iff_nsmul_eq_zero]
  exact Subtype.ext ann

end DyadicDescent
#print axioms DyadicDescent.relative_tower_splitting_degree

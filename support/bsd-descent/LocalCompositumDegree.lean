import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field

namespace DyadicDescent
open IntermediateField Polynomial

/-- After adjoining the local base, the image of a global primitive element
still generates the compositum, and its local degree cannot increase. -/
theorem local_compositum_degree {F L V W : Type*} [Field F] [Field L] [Field V] [Field W]
    [Algebra F L] [FiniteDimensional F L] [Algebra F V] [Algebra V W] [Algebra F W]
    [IsScalarTower F V W] (j : L →ₐ[F] W) (x : L) (gen : adjoin F {x} = ⊤) :
    adjoin V (Set.range j) = adjoin V {j x} ∧
      Module.finrank V (adjoin V (Set.range j)) ≤ Module.finrank F L := by
  let M := adjoin V ({j x} : Set W)
  have incl : ∀ y : L, j y ∈ M := by
    intro y
    have mem : y ∈ adjoin F {x} := gen ▸ Set.mem_univ y
    refine adjoin_induction F (p := fun z _ => j z ∈ M) ?_ ?_ ?_ ?_ ?_ mem
    · rintro _ (rfl : _ = x)
      exact subset_adjoin _ _ (Set.mem_singleton _)
    · intro r
      rw [j.commutes,IsScalarTower.algebraMap_apply F V W]
      exact M.algebraMap_mem _
    · intro u v _ _ hu hv
      simpa using M.add_mem hu hv
    · intro u _ hu
      simpa using M.inv_mem hu
    · intro u v _ _ hu hv
      simpa using M.mul_mem hu hv
  have eq : adjoin V (Set.range j) = M := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨y,rfl⟩; exact incl y))
    (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin _ _ ⟨x,rfl⟩)))
  refine ⟨eq,?_⟩
  let : Algebra L W := j.toRingHom.toAlgebra
  let : IsScalarTower F L W := IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  have hx := IsIntegral.of_finite F x
  have hi : IsIntegral F (j x) := hx.map j
  rw [eq,show Module.finrank V M = _ from adjoin.finrank hi.tower_top]
  have dvd := minpoly.dvd_map_of_isScalarTower' F V W x
  have bound := natDegree_le_of_dvd dvd ((minpoly.monic hx).map (algebraMap F V)).ne_zero
  change (minpoly V (j x)).natDegree ≤ _ at bound
  have rank := adjoin.finrank hx
  rw [gen,finrank_top'] at rank
  simpa only [natDegree_map,rank] using bound

end DyadicDescent
#print axioms DyadicDescent.local_compositum_degree

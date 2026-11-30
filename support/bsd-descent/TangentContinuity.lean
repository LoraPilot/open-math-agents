import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

namespace DyadicDescent

/-- A sign cochain determined by the images of the two radicals is continuous for the Krull topology. -/
theorem continuous_of_two_radicals {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [TopologicalSpace A] (t v : L) (f : (L ≃ₐ[K] L) → A)
    (determined : ∀ g h : L ≃ₐ[K] L, g t=h t → g v=h v → f g=f h) : Continuous f := by
  apply continuous_def.mpr
  intro U _
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have near (w : L) : ∀ᶠ h : L ≃ₐ[K] L in nhds g, h w=g w := by
    let H := MulAction.stabilizer (L ≃ₐ[K] L) w
    have op : IsOpen (H : Set (L ≃ₐ[K] L)) := stabilizer_isOpen_of_isIntegral w
    have op' := op.preimage (continuous_const.mul continuous_id : Continuous (fun h : L ≃ₐ[K] L => g⁻¹*h))
    have mem : g ∈ (fun h : L ≃ₐ[K] L => g⁻¹*h) ⁻¹' (H : Set (L ≃ₐ[K] L)) := by simp
    filter_upwards [op'.mem_nhds mem] with h hh
    change g.symm (h w)=w at hh
    exact g.symm_apply_eq.mp hh
  filter_upwards [near t,near v] with h ht hv
  change f h ∈ U
  rw [determined h g ht hv]
  exact hg
end DyadicDescent
#print axioms DyadicDescent.continuous_of_two_radicals

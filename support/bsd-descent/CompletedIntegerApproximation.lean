import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Tactic

/-! Integral representatives to prescribed precision in a completed finite place. -/
namespace DyadicDescent
open IsDedekindDomain
open scoped WithZeroTopology

theorem completed_integer_approximation {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (x : v.adicCompletionIntegers K) (γ : (WithZero (Multiplicative ℤ))ˣ) (small : (γ : WithZero (Multiplicative ℤ)) ≤ 1) :
    ∃ a : R, Valued.v (algebraMap R (v.adicCompletion K) a - x) < (γ : WithZero (Multiplicative ℤ)) := by
  let F := v.adicCompletion K
  let ball := {y : F | Valued.v (y-(x:F)) < (γ : WithZero (Multiplicative ℤ))}
  have op : IsOpen ball := by
    apply isOpen_lt _ continuous_const
    exact (Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)).comp
      (continuous_id.sub continuous_const)
  obtain ⟨k,hk⟩ := (v.denseRange_algebraMap K).exists_mem_open op
    (show ball.Nonempty from ⟨x,by simp [ball]⟩)
  change Valued.v (algebraMap K F k - (x:F)) < (γ : WithZero (Multiplicative ℤ)) at hk
  have ki : v.valuation K k ≤ 1 := by
    calc
      _ = Valued.v ((algebraMap K F k - (x:F)) + x) := by rw [sub_add_cancel]; exact (v.valuedAdicCompletion_eq_valuation' k).symm
      _ ≤ _ := Valued.v.map_add _ _
      _ ≤ 1 := max_le (hk.le.trans small) x.property
  obtain ⟨a,ha⟩ := v.exists_valuation_sub_lt_of_integer ki γ
  refine ⟨a,?_⟩
  have diff : algebraMap R F a - (x:F) =
      algebraMap K F (algebraMap R K a-k) + (algebraMap K F k-x) := by
    rw [map_sub,← IsScalarTower.algebraMap_apply]; ring
  rw [diff]
  apply lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt _ hk)
  exact (v.valuedAdicCompletion_eq_valuation' _).trans_lt ha

end DyadicDescent
#print axioms DyadicDescent.completed_integer_approximation

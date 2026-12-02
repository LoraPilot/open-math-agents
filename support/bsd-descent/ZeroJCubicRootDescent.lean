import ZeroJDescentPair
import Mathlib.FieldTheory.Galois.Basic

/-! A short rational Mordell curve cannot first acquire a point of order
two over a Galois cubic field. -/
namespace DyadicDescent
open WeierstrassCurve

theorem mordell_root_of_two_torsion (L : Type) [Field L] [NumberField L]
    (b : ℚ) :
    let E : Affine ℚ := ⟨0,0,0,0,b⟩
    ∀ [_inst : (E.baseChange L).IsElliptic] [DecidableEq L], ∀ P : (E.baseChange L).Point, P ≠ 0 → 2 • P = 0 → ∃ x : L, x^3 = algebraMap ℚ L (-b) := by
  classical
  intro E inst dec P np two
  cases P with
  | zero => exact (np rfl).elim
  | some x y h =>
    rw [two_nsmul] at two
    have hy := ((Affine.Point.some.injEq ..).mp (eq_neg_of_add_eq_zero_left two)).2
    change y = -y - (E.baseChange L).a₁*x - (E.baseChange L).a₃ at hy
    simp [E,WeierstrassCurve.baseChange,WeierstrassCurve.map] at hy
    have he := ((E.baseChange L).equation_iff x y).mp h.1
    simp [E,WeierstrassCurve.baseChange,WeierstrassCurve.map] at he
    refine ⟨x,?_⟩
    rw [map_neg]
    change x^3 = -(b:L)
    linear_combination -he + y*hy/2

theorem mordell_cubic_torsion_root_descends (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (degree : Module.finrank ℚ L = 3) (b : ℚ) (nb : b ≠ 0) :
    let E : Affine ℚ := ⟨0,0,0,0,b⟩
    ∀ [_inst : (E.baseChange L).IsElliptic] [DecidableEq L], ∀ P : (E.baseChange L).Point, P ≠ 0 → 2 • P = 0 → ∃ r : ℚ, r^3 = -b := by
  classical
  intro E inst dec P np two
  obtain ⟨x,root⟩ := mordell_root_of_two_torsion L b P np two
  have nx : x ≠ 0 := by
    rintro rfl
    exact (map_ne_zero (algebraMap ℚ L)).mpr (neg_ne_zero.mpr nb) (by simpa using root.symm)
  obtain ⟨r,hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := L) x).mpr (by
    intro g
    have same : (g x)^3=x^3 := by rw [←map_pow,root,g.commutes]
    apply sub_eq_zero.mp
    apply zero_j_source_only_root L (Or.inr degree) nx
    linear_combination same)
  refine ⟨r,(algebraMap ℚ L).injective ?_⟩
  rw [map_pow,hr,root]

end DyadicDescent
#print axioms DyadicDescent.mordell_cubic_torsion_root_descends

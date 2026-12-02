import ZeroJEvenRepresentatives
import NumberFieldVariableChange

/-! Rational two-torsion in Sha on the short Mordell models of the eight
squareclasses supported on two and three. -/
namespace DyadicDescent
open WeierstrassCurve

theorem zero_j_smooth_mordell_sha_two (d : ℤ) (hd : d ∣ 6) (t : ℚ) (nt : t ≠ 0) :
    let c := (d:ℚ)*t^2
    let E : Affine ℚ := ⟨0,0,0,0,-c^3⟩
    ∀ S : E.tateShafarevich, 2 • S = 0 → S = 0 := by
  intro c E S two
  have nd : d ≠ 0 := by rintro rfl; norm_num at hd
  have nc : c ≠ 0 := mul_ne_zero (by exact_mod_cast nd) (pow_ne_zero _ nt)
  have disc : E.Δ = -432*c^6 := by
    simp [E,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]; ring
  let : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (disc ▸
    mul_ne_zero (by norm_num) (pow_ne_zero _ nc))⟩
  let C : VariableChange ℚ := ⟨Units.mk0 t nt,c,0,0⟩
  have model : C • E = descentModel (3*(d:ℚ)) (3*(d:ℚ)^2) := by
    rw [variableChange_def]
    ext <;> simp [C,E,c,descentModel,Units.val_inv_eq_inv_val] <;> field_simp <;> ring
  obtain ⟨f,inj⟩ : ∃ f : E.tateShafarevich →+ (descentModel (3*(d:ℚ)) (3*(d:ℚ)^2)).tateShafarevich,
      Function.Injective f := model ▸ BSDRootTransport.sha_embedding_of_variable_change E C
  have kill : 2 • f S = 0 := by rw [←map_nsmul,two,map_zero]
  apply inj
  rw [map_zero]
  by_cases odd : Odd d
  · exact zero_j_odd_smooth_sha_two d odd 1 (by simpa using hd) _ kill
  · have bound := Nat.le_of_dvd (by decide : 0 < 6) (Int.natAbs_dvd_natAbs.mpr hd)
    have sign := Int.natAbs_eq d
    have lo : -6 ≤ d := by omega
    have hi : d ≤ 6 := by omega
    apply zero_j_even_representatives_sha_two d _ _ kill
    clear * - hd odd lo hi
    interval_cases d <;> norm_num at *

end DyadicDescent
#print axioms DyadicDescent.zero_j_smooth_mordell_sha_two

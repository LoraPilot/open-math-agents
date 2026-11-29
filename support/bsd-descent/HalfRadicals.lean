import MergedShaTwo

/-! Coordinate fields of halves in two-descent. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch.TwoDescent

/-- Over a field containing the two-division roots and the initial x-coordinate,
the coordinates of a chosen half generate exactly the three square roots.
The criterion also applies when one square root vanishes. -/
theorem half_coordinates_mem_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero L] (F : IntermediateField K L) (W : Affine L) {x u v w a b c : L}
    (h₁ : W.a₁ ∈ F) (h₃ : W.a₃ ∈ F) (hx : x ∈ F)
    (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (ha : x-u=a^2) (hb : x-v=b^2) (hc : x-w=c^2) :
    halfX x a b c ∈ F ∧ halfY W x a b c ∈ F ↔ a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  let U := halfX x a b c
  let R := (a+b)*(a+c)*(b+c)
  have nab : a+b ≠ 0 := by intro h; apply huv; linear_combination hb-ha-(a-b)*h
  have nac : a+c ≠ 0 := by intro h; apply huw; linear_combination hc-ha-(a-c)*h
  have nbc : b+c ≠ 0 := by intro h; apply hvw; linear_combination hc-hb-(b-c)*h
  have du : U-u=(a+b)*(a+c) := by unfold U halfX; linear_combination ha
  have dv : U-v=(a+b)*(b+c) := by unfold U halfX; linear_combination hb
  have dw : U-w=(a+c)*(b+c) := by unfold U halfX; linear_combination hc
  have two : (2:L) ∈ F := F.natCast_mem 2
  constructor
  · rintro ⟨hU,hY⟩
    have hR : R ∈ F := by
      have eq : R = halfY W x a b c + (W.a₁*U+W.a₃)/2 := by unfold halfY R U; ring
      rw [eq]; exact F.add_mem hY (F.div_mem (F.add_mem (F.mul_mem h₁ hU) h₃) two)
    have bc : b+c ∈ F := by
      have eq : b+c=R/(U-u) := by apply (eq_div_iff (du ▸ mul_ne_zero nab nac)).mpr; rw [du]; unfold R; ring
      rw [eq]; exact F.div_mem hR (F.sub_mem hU hu)
    have ac : a+c ∈ F := by
      have eq : a+c=R/(U-v) := by apply (eq_div_iff (dv ▸ mul_ne_zero nab nbc)).mpr; rw [dv]; unfold R; ring
      rw [eq]; exact F.div_mem hR (F.sub_mem hU hv)
    have ab : a+b ∈ F := by
      have eq : a+b=R/(U-w) := by apply (eq_div_iff (dw ▸ mul_ne_zero nac nbc)).mpr; rw [dw]; unfold R; ring
      rw [eq]; exact F.div_mem hR (F.sub_mem hU hw)
    have ma : a ∈ F := by
      rw [show a=((a+b)+(a+c)-(b+c))/2 by ring]
      exact F.div_mem (F.sub_mem (F.add_mem ab ac) bc) two
    exact ⟨ma,by simpa using F.sub_mem ab ma,by simpa using F.sub_mem ac ma⟩
  · rintro ⟨ma,mb,mc⟩
    have mU : U ∈ F := F.add_mem (F.add_mem (F.add_mem hx (F.mul_mem ma mb)) (F.mul_mem ma mc)) (F.mul_mem mb mc)
    exact ⟨mU,F.sub_mem (F.mul_mem (F.mul_mem (F.add_mem ma mb) (F.add_mem ma mc)) (F.add_mem mb mc))
      (F.div_mem (F.add_mem (F.mul_mem h₁ mU) h₃) two)⟩

end DyadicDescent
#print axioms DyadicDescent.half_coordinates_mem_iff

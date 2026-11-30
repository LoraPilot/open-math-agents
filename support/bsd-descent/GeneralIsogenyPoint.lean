import GeneralIsogenyComposition
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace DyadicDescent
open WeierstrassCurve
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

def descentModel (a b : K) : Affine K := ⟨0,a,0,b,0⟩

omit [CharZero K] in
theorem model_eq (a b x y : K) :
    (descentModel a b).Equation x y ↔ y^2=x^3+a*x^2+b*x := by
  simp [Affine.equation_iff,descentModel]

theorem model_smooth (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    {x y : K} (h : y^2=x^3+a*x^2+b*x) : (descentModel a b).Nonsingular x y := by
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero _).mp ((model_eq ..).mpr h)
  have eq : (descentModel a b).Δ = 16*b^2*(a^2-4*b) := by
    simp [descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
    ring
  rw [eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hb)) hd

noncomputable def descentIsogeny (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (descentModel a b).Point → (descentModel (-2*a) (a^2-4*b)).Point
  | .zero => 0
  | .some x y h => if hx : x=0 then 0 else
      .some ((y/x)^2) (y*(1-b/x^2)) (model_smooth _ _ hd
        (by rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]; exact mul_ne_zero (by norm_num) hb)
        (by linear_combination general_two_isogeny_image a b x y hx ((model_eq ..).mp h.1)))


theorem descentIsogeny_kernel (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (P : (descentModel a b).Point) :
    descentIsogeny a b hb hd P = 0 ↔ P=0 ∨
      P=.some 0 0 (model_smooth a b hb hd (by ring)) := by
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | some x y h =>
    by_cases hx : x=0
    · subst x
      have hy : y=0 := by simpa using (model_eq ..).mp h.1
      subst y
      simp [descentIsogeny]
    · simp [descentIsogeny,hx,Affine.Point.some.injEq]

theorem descentIsogeny_neg (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (P : (descentModel a b).Point) :
    descentIsogeny a b hb hd (-P) = -descentIsogeny a b hb hd P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some]
    by_cases hx : x=0
    · simp [descentIsogeny,hx]
    · simp only [descentIsogeny,dif_neg hx]
      rw [Affine.Point.neg_some]
      simp [Affine.negY,descentModel,neg_div]

/-- Translation by (0,0) interchanges the two lifts over the affine chart. -/
theorem descentIsogeny_translate (a b x y : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (hx : x ≠ 0) (h : (descentModel a b).Nonsingular x y) :
    descentIsogeny a b hb hd (.some x y h + .some 0 0 (model_smooth a b hb hd (by ring))) =
      descentIsogeny a b hb hd (.some x y h) := by
  have curve := (model_eq ..).mp h.1
  have lift : (descentModel a b).Nonsingular (b/x) (-b*y/x^2) := by
    apply model_smooth _ _ hb hd
    field_simp [hx]
    grind
  have translate : Affine.Point.some x y h + .some 0 0 (model_smooth a b hb hd (by ring)) =
      .some (b/x) (-b*y/x^2) lift := by
    rw [Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq]
    constructor <;> simp [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,
      Affine.slope,hx,descentModel] <;> field_simp [hx] <;> grind
  rw [translate]
  simp only [descentIsogeny,dif_neg hx,dif_neg (div_ne_zero hb hx),Affine.Point.some.injEq]
  constructor <;> field_simp [hx,hb] <;> ring

/-- The two successive explicit isogenies kill precisely the geometric two-torsion. -/
theorem descentIsogeny_twice_kernel (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0) (P : (descentModel a b).Point) :
    descentIsogeny _ _ hd hd' (descentIsogeny a b hb hd P) = 0 ↔ P+P=0 := by
  cases P with
  | zero => exact ⟨fun _ => zero_add _,fun _ => rfl⟩
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      rw [Affine.Point.add_self_of_Y_eq (by simp [descentModel,Affine.negY])]
      by_cases hx : x = 0 <;> simp [descentIsogeny,hx]
    · have hx : x ≠ 0 := by
        rintro rfl
        exact hy (by simpa using (model_eq ..).mp h.1)
      have ny : y ≠ (descentModel a b).negY x y := by
        simp only [descentModel,Affine.negY,zero_mul,sub_zero]
        intro eq
        apply hy
        linear_combination eq / 2
      rw [Affine.Point.add_self_of_Y_ne ny]
      simp [descentIsogeny,hx,hy]

end DyadicDescent
#print axioms DyadicDescent.descentIsogeny_kernel
#print axioms DyadicDescent.descentIsogeny_neg
#print axioms DyadicDescent.descentIsogeny_translate
#print axioms DyadicDescent.descentIsogeny_twice_kernel

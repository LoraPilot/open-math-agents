import TangentShaMembership

/-! Local regular lifts are detected on the affine quartic by a nonzero tangent value. -/

namespace DyadicDescent

theorem regular_tangent_chart_iff_squareclass {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b r X Y Z c : K) (nr : r ≠ 0) (nz : Z ≠ 0) (nc : c ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) :
    let j := algebraMap K V
    HasRegularTangentChart V a b r X Y Z c ↔
      ∃ u w : V,
        j r*w^2=(j r)^2*u^4-2*j a*j r*u^2+((j a)^2-4*j b) ∧
        let e := conicPolar (j b) (j r) (j X) (j Y) (j Z) (j r*u^2-j a) 1 w
        e ≠ 0 ∧ IsSquare (e/j c) := by
  intro j
  have ncv := (map_ne_zero j).mpr nc
  constructor
  · rintro ⟨u,w,s,h,ns,curve,ev,_,_⟩
    refine ⟨u,w,curve,?_,s,?_⟩
    · exact ev ▸ mul_ne_zero ncv (pow_ne_zero 2 ns)
    · rw [ev,mul_div_cancel_left₀ _ ncv,pow_two]
  · rintro ⟨u,w,curve,ne,s,hs⟩
    have ev := (div_eq_iff ncv).mp hs
    rw [mul_comm (s*s),←pow_two] at ev
    have ns : s ≠ 0 := by rintro rfl; exact ne (by simpa using ev)
    have mapped : (j X)^2=4*j b*(j Y)^2+j r*(j Z)^2 := by simpa [map_ofNat] using congrArg j base
    obtain ⟨h,cross,quad⟩ := (tangent_lift_quadrics (j b) (j r) (j X) (j Y) (j Z)
      (j r*u^2-j a) 1 (j c) s mapped ((map_ne_zero j).mpr nr) ((map_ne_zero j).mpr nz) ns).mp
      ⟨w,by linear_combination -curve,ev⟩
    exact ⟨u,w,s,h,ns,curve,ev,by simpa using cross,by simpa using quad⟩

end DyadicDescent
#print axioms DyadicDescent.regular_tangent_chart_iff_squareclass

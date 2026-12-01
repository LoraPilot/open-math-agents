import TangentTwistEquality

/-! A quadratic norm obstruction to a ratio quartic, including points at infinity. -/

namespace DyadicDescent
open NumberField IsDedekindDomain

theorem norm_of_soluble_ratio_quartic {K V : Type} [Field K] [Field V] [CharZero V] [Algebra K V]
    (a b r : K) (nr : r ≠ 0) (sol : LocallySolubleQuartic V a b r) :
    ∃ x y : V, x^2-algebraMap K V r*y^2=algebraMap K V b := by
  let j := algebraMap K V
  have rr := (map_ne_zero j).mpr nr
  obtain ⟨u,v,w,n,eq⟩ := sol
  change j r*w^2=(j r)^2*u^4-2*j a*j r*u^2*v^2+((j a)^2-4*j b)*v^4 at eq
  by_cases hv : v=0
  · subst v
    have hu := n.resolve_right (by simp)
    let t := w/u^2
    have rt : t^2=j r := by
      dsimp [t]
      field_simp [hu]
      apply mul_left_cancel₀ rr
      linear_combination eq
    have nt : t ≠ 0 := fun h => rr (by simpa [h] using rt.symm)
    refine ⟨(j b+1)/2,(j b-1)/(2*t),?_⟩
    change _ - j r * _ = j b
    rw [←rt]
    field_simp [nt]
    ring
  · refine ⟨(j r*u^2-j a*v^2)/(2*v^2),w/(2*v^2),?_⟩
    field_simp [hv]
    linear_combination -eq

theorem ratio_quartic_fails_at_prime {K : Type} [Field K] [NumberField K]
    (a b r : K) (nr : r ≠ 0) (p : HeightOneSpectrum (𝓞 K))
    (obstruction : ¬ ∃ x y : p.adicCompletion K,
      x^2-algebraMap K _ r*y^2=algebraMap K _ b) :
    ¬ LocallySolubleQuartic (p.adicCompletion K) a b r := by
  have : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
  exact fun sol => obstruction (norm_of_soluble_ratio_quartic a b r nr sol)

end DyadicDescent
#print axioms DyadicDescent.ratio_quartic_fails_at_prime

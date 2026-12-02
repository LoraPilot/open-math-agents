import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The abscissa squareclass law on a nonvertical chord through distinct
abscissas, using the derivative coefficient at a rational two-torsion root. -/
namespace DyadicDescent

theorem chord_squareclass_product {K : Type*} [Field K] [DecidableEq K]
    (a b m k u v : K) (nb : b ≠ 0) (distinct : u ≠ v)
    (hu : (m*u+k)^2=u^3+a*u^2+b*u) (hv : (m*v+k)^2=v^3+a*v^2+b*v) :
    let w := m^2-a-u-v
    let label (x : K) := if x=0 then b else x
    IsSquare (label u * label v * label w) := by
  intro w label
  have pair : u*v+u*w+v*w=b-2*m*k := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr distinct)
    dsimp [w]; linear_combination hu-hv
  have prod : u*v*w=k^2 := by
    linear_combination (norm := ring) u*pair-hu
  by_cases zero : k=0
  · have eq : u*v*w=0 := by simpa [zero] using prod
    rw [zero] at pair
    rcases mul_eq_zero.mp eq with uv | z
    · rcases mul_eq_zero.mp uv with z | z
      · have nv : v ≠ 0 := fun h => distinct (z.trans h.symm)
        have rel : v*w=b := by simpa [z] using pair
        have nw : w ≠ 0 := by intro h; exact nb (by simpa [h] using rel.symm)
        exact ⟨b,by simp [label,z,nv,nw,mul_assoc,rel]⟩
      · have nu : u ≠ 0 := fun h => distinct (h.trans z.symm)
        have rel : u*w=b := by simpa [z] using pair
        have nw : w ≠ 0 := by intro h; exact nb (by simpa [h] using rel.symm)
        refine ⟨b,?_⟩
        simp only [label,if_neg nu,if_pos z,if_neg nw]
        linear_combination b*rel
    · have rel : u*v=b := by simpa [z] using pair
      have nu : u ≠ 0 := by intro h; exact nb (by simpa [h] using rel.symm)
      have nv : v ≠ 0 := by intro h; exact nb (by simpa [h] using rel.symm)
      exact ⟨b,by simp [label,z,nu,nv,rel]⟩
  · have nonzero : u*v*w ≠ 0 := prod ▸ pow_ne_zero 2 zero
    have nu : u ≠ 0 := by intro h; simp [h] at nonzero
    have nv : v ≠ 0 := by intro h; simp [h] at nonzero
    have nw : w ≠ 0 := by intro h; simp [h] at nonzero
    exact ⟨k,by simpa [label,nu,nv,nw,pow_two] using prod⟩

end DyadicDescent
#print axioms DyadicDescent.chord_squareclass_product

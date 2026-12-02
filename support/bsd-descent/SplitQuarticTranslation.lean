import QuarticShaMembership

namespace DyadicDescent

/-- Translating by the two-torsion point with abscissa p multiplies the quartic label by p. -/
theorem split_quartic_translate {K : Type*} [Field K] (p q r : K) (nr : r ≠ 0)
    (u v w : K) (n : u ≠ 0 ∨ v ≠ 0)
    (h : r*w^2 = (r*u^2-p*v^2)*(r*u^2-q*v^2)) :
    ∃ U V W : K, (U ≠ 0 ∨ V ≠ 0) ∧
      (r*p)*W^2 = ((r*p)*U^2-p*V^2)*((r*p)*U^2-q*V^2) := by
  let D := r*u^2-p*v^2
  by_cases z : D = 0
  · have eq : r*u^2 = p*v^2 := sub_eq_zero.mp z
    have nv : v ≠ 0 := by
      intro zv
      rw [zv] at eq
      simp [nr] at eq
      exact n.elim (fun nu => nu eq) (fun nv => nv zv)
    refine ⟨v,0,r*u*v,Or.inl nv,?_⟩
    linear_combination r^2*p*v^2*eq
  · refine ⟨w,D,D*(p-q)*u*v,Or.inr z,?_⟩
    have hp : (r*p)*w^2-p*D^2 = p*D*(p-q)*v^2 := by
      dsimp [D]; linear_combination p*h
    have hq : (r*p)*w^2-q*D^2 = D*(p-q)*r*u^2 := by
      dsimp [D]; linear_combination p*h
    rw [hp,hq]
    ring

end DyadicDescent
#print axioms DyadicDescent.split_quartic_translate

import Mathlib.Algebra.Group.Hom.End
import Mathlib.Tactic

/-! Quadratic conjugation on coherent dyadic towers. -/
namespace DyadicDescent

/-- Sum and difference with the conjugate detect a tower, even if both
annihilate its bottom. In that case at most one level is lost. -/
theorem quadratic_trace_tower {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (inv : ∀ x, σ (σ x) = x) (S : ℕ → A) (nz : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (half : ∀ n, 2 • S (n+1) = S n) :
    ∃ (f : A →+ A) (j : ℕ), j ≤ 1 ∧ f (S j) ≠ 0 ∧ 2 • f (S j) = 0 ∧
      (∀ n, 2 • f (S (j+n+1)) = f (S (j+n))) ∧
      ((∀ x, f x = x + σ x ∧ σ (f x) = f x) ∨
       (∀ x, f x = x - σ x ∧ σ (f x) = -f x)) := by
  let p := AddMonoidHom.id A + σ
  let m := AddMonoidHom.id A - σ
  have pos (x : A) : p x = x + σ x ∧ σ (p x) = p x := by
    change _ ∧ σ (x + σ x) = x + σ x
    exact ⟨rfl, by rw [map_add, inv, add_comm]⟩
  have neg (x : A) : m x = x - σ x ∧ σ (m x) = -m x := by
    change _ ∧ σ (x - σ x) = -(x - σ x)
    exact ⟨rfl, by rw [map_sub, inv, neg_sub]⟩
  have step (f : A →+ A) (n : ℕ) : 2 • f (S (n+1)) = f (S n) := by
    rw [← map_nsmul, half]
  have bottom (f : A →+ A) : 2 • f (S 0) = 0 := by rw [← map_nsmul, two, map_zero]
  by_cases hp : p (S 0) = 0
  · by_cases hm : m (S 0) = 0
    · by_cases hp1 : p (S 1) = 0
      · have hm1 : m (S 1) ≠ 0 := by
          intro h
          apply nz
          rw [← half 0, two_nsmul]
          change S 1 + σ (S 1) = 0 at hp1
          change S 1 - σ (S 1) = 0 at h
          simpa only [← sub_eq_zero.mp h] using hp1
        exact ⟨m,1,by decide,hm1,(step m 0).trans hm,fun n => step m (1+n),Or.inr neg⟩
      · exact ⟨p,1,by decide,hp1,(step p 0).trans hp,fun n => step p (1+n),Or.inl pos⟩
    · exact ⟨m,0,by decide,hm,bottom m,fun n => step m (0+n),Or.inr neg⟩
  · exact ⟨p,0,by decide,hp,bottom p,fun n => step p (0+n),Or.inl pos⟩

end DyadicDescent
#print axioms DyadicDescent.quadratic_trace_tower

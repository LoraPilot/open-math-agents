import IsogenyFiberDepth

namespace DyadicDescent

/-- A character annihilating the dual kernel tests every correction at once.
Only its restriction to the forward image needs to have bounded exponent. -/
theorem isogeny_depth_obstruction_of_character {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ A) (double : ∀ x, g (f x)=2 • x)
    (w : B) (n : ℕ) (χ : B →+ C) (kernel : g.ker ≤ χ.ker)
    (kill : ∀ x : A, (2^n : ℕ) • χ (f x)=0) (detect : χ w ≠ 0) :
    ∀ x : A, (2^(n+1) : ℕ) • x ≠ g w := by
  intro x hx
  obtain ⟨d,y,hy⟩ := (isogeny_fiber_depth_iff f g double w n).mp ⟨x,hx⟩
  have zero : χ d.val = 0 := kernel d.property
  have h := congrArg χ hy
  rw [map_add,zero,add_zero,map_nsmul,kill] at h
  exact detect h

end DyadicDescent
#print axioms DyadicDescent.isogeny_depth_obstruction_of_character

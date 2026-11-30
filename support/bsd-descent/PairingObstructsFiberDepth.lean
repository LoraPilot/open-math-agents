import UniformIsogenyFiberDepth

namespace DyadicDescent

/-- A separate finite-order pairing witness for each possible correction bounds
the dyadic depth of the projected class. -/
theorem bounded_projected_depth_of_pairing_witnesses {A B C M : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup M]
    (f : A →+ B) (g : B →+ A) [Finite g.ker] (double : ∀ x, g (f x)=2 • x)
    (w : B) (pair : B →+ C →+ M)
    (detect : ∀ d : g.ker, ∃ (n : ℕ) (y : C),
      (2^n : ℕ) • y = 0 ∧ pair (w+d.val) y ≠ 0) :
    ∃ n : ℕ, ∀ x : A, (2^(n+1) : ℕ) • x ≠ g w := by
  classical
  by_contra! deep
  obtain ⟨d,h⟩ := (uniform_isogeny_fiber_depth f g double w).mp deep
  obtain ⟨n,y,kill,nz⟩ := detect d
  obtain ⟨x,hx⟩ := h n
  apply nz
  rw [hx,map_nsmul,AddMonoidHom.nsmul_apply,←map_nsmul,kill,map_zero]

end DyadicDescent

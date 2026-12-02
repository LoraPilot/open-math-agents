import ProjectiveSplitQuartic

/-! A homogeneous quartic for the split twist, including secants with zero denominator. -/
namespace DyadicDescent

theorem binary_split_quartic_iff {K : Type} [Field K] [CharZero K] (a B r d u x : K)
    (base : r*u^2-(a+2*B)=d*x^2) (smooth : a+2*B ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0) :
    SolubleSplitTwist K a B r d ↔
      ∃ s t W : K, (s ≠ 0 ∨ t ≠ 0) ∧
        let D := r*t^2-d*s^2
        let N := u*D-2*t*(r*u*t-d*x*s)
        r*N^2-(a-2*B)*D^2=r*d*W^2 := by
  constructor
  · intro sol
    rcases (projective_split_quartic_iff a B r d u x base smooth nr nd).mp sol with
      ⟨⟨R,hR⟩,⟨E,hE⟩⟩ | ⟨Y,hY⟩ | ⟨q,W,_,eq⟩
    · have ne : E ≠ 0 := by intro z; exact nd (by simp [hE,z])
      let N := -2*E*(r*u*E-d*x*R)
      refine ⟨R,E,N/E,Or.inr ne,?_⟩
      have zero : r*E^2-d*R^2=0 := by rw [hR,hE]; ring
      dsimp only
      rw [zero]; simp only [mul_zero,zero_sub,zero_pow (by decide : 2 ≠ 0),sub_zero]
      dsimp [N]; rw [hE]; field_simp [ne]
    · refine ⟨1,0,-d*Y,Or.inl one_ne_zero,?_⟩
      dsimp only; linear_combination d^2*hY
    · exact ⟨q,1,W,Or.inr one_ne_zero,by simpa using eq⟩
  · rintro ⟨s,t,W,nonzero,eq⟩
    let D := r*t^2-d*s^2
    let h := -2*(r*u*t-d*x*s)
    let N := u*D+t*h
    let X := x*D+s*h
    have first : r*N^2-(a+2*B)*D^2=d*X^2 := by
      dsimp [N,X,D,h]; linear_combination (r*t^2-d*s^2)^2*base
    have nz : N ≠ 0 ∨ D ≠ 0 := by
      by_contra! bad
      obtain ⟨n,z⟩ := bad
      have nt : t ≠ 0 := by
        intro ht
        have hs := nonzero.resolve_right (fun nt => nt ht)
        exact (mul_ne_zero nd (pow_ne_zero 2 hs)) (by simpa [D,ht] using z)
      have hh : h=0 := (mul_eq_zero.mp (by simpa [N,z] using n : t*h=0)).resolve_left nt
      have rel : r*u*t=d*x*s := by dsimp [h] at hh; linear_combination -hh/2
      have impossible : r*t^2*(a+2*B)=0 := by
        dsimp [D] at z; linear_combination -r*t^2*base+(r*u*t+d*x*s)*rel-d*x^2*z
      exact (mul_ne_zero (mul_ne_zero nr (pow_ne_zero 2 nt)) smooth) impossible
    refine ⟨N,D,X,W,nz,first,?_⟩
    change r*N^2-(a-2*B)*D^2=r*d*W^2
    dsimp [N,h,D]; dsimp only at eq; linear_combination eq

end DyadicDescent
#print axioms DyadicDescent.binary_split_quartic_iff

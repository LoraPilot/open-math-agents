import GlobalSupport
namespace TwistCertificate

theorem squareclass_rep (r : ℚ) (hr : r ≠ 0) :
    ∃ d : ℤ, ∃ t : ℚ, d ≠ 0 ∧ t ≠ 0 ∧ Squarefree d.natAbs ∧ r = d*t^2 := by
  let m : ℤ := r.num * r.den
  obtain ⟨a,k,h,hs⟩ := Nat.sq_mul_squarefree m.natAbs
  have sign := Int.natAbs_eq m
  have hc : ((k : ℤ)^2*(a : ℤ)) = (m.natAbs : ℤ) := by exact_mod_cast h
  have hh : ∃ d : ℤ, Squarefree d.natAbs ∧ (k : ℤ)^2*d = m := by
    rcases sign with H|H
    · exact ⟨a,by simpa using hs,by omega⟩
    · refine ⟨-(a : ℤ),by simpa using hs,?_⟩
      rw [mul_neg]; omega
  obtain ⟨d,hd,H⟩ := hh
  have den : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have he : r = d*((k : ℚ)/r.den)^2 := by
    have hh' : (k : ℚ)^2*(d : ℚ) = (r.num : ℚ)*r.den := by exact_mod_cast H
    conv_lhs => rw [← r.num_div_den]
    field_simp [den]
    linear_combination -hh'
  exact ⟨d,_,fun z => hr (by simp [z] at he; exact he),fun z => hr (by simpa [z] using he),hd,he⟩

def RationalPoint (K : Type*) [Field K] [CharZero K] (b : ℤ) (r : ℚ) : Prop :=
  ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ CongruentOne.cover (b : K) (r : K) u v w

theorem change_squareclass (K : Type*) [Field K] [CharZero K] (b d : ℤ) (t : ℚ) (ht : t ≠ 0) :
    RationalPoint K b (d*t^2) ↔ Point K b d := by
  have T : (t : K) ≠ 0 := by exact_mod_cast ht
  constructor
  · rintro ⟨u,v,w,h,hc⟩
    refine ⟨t*u,v,t*w,h.imp (mul_ne_zero T) id,?_⟩
    simp only [CongruentOne.cover,Rat.cast_mul,Rat.cast_intCast,Rat.cast_pow] at hc
    unfold CongruentOne.cover
    linear_combination hc
  · rintro ⟨u,v,w,h,hc⟩
    refine ⟨u/t,v,w/t,h.imp (fun hn => div_ne_zero hn T) id,?_⟩
    simp only [CongruentOne.cover,Rat.cast_mul,Rat.cast_intCast,Rat.cast_pow]
    unfold CongruentOne.cover at hc
    field_simp [T]
    linear_combination hc

theorem rational_descent_of_certificate (p : ℕ) [Fact p.Prime] (hp : DescentPrime p)
    (r : ℚ) (hr : r ≠ 0) (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (realPoint : RationalPoint ℝ b r)
    (finitePoints : ∀ (q : ℕ) [Fact q.Prime], RationalPoint ℚ_[q] b r) :
    RationalPoint ℚ b r := by
  obtain ⟨d,t,hd,ht,hs,rfl⟩ := squareclass_rep r hr
  have H : LocallySoluble b d := ⟨(change_squareclass _ _ _ _ ht).mp realPoint,
    fun q _ => (change_squareclass _ _ _ _ ht).mp (finitePoints q)⟩
  apply (change_squareclass _ _ _ _ ht).mpr
  obtain ⟨a,c⟩ := squarefree_points p hp d hd hs
  rcases hb with rfl|rfl
  · exact a H
  · exact c H

theorem rational_descent (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (r : ℚ) (hr : r ≠ 0) (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (realPoint : RationalPoint ℝ b r)
    (finitePoints : ∀ (q : ℕ) [Fact q.Prime], RationalPoint ℚ_[q] b r) :
    RationalPoint ℚ b r :=
  rational_descent_of_certificate p (Or.inl hp) r hr b hb realPoint finitePoints

/-- A fourth-power change of the quartic coefficient rescales its second coordinate. -/
theorem scale_sixteen (K : Type*) [Field K] [CharZero K] (b : ℤ) (r : ℚ) :
    RationalPoint K (16*b) r ↔ RationalPoint K b r := by
  constructor
  · rintro ⟨u,v,w,huv,h⟩
    refine ⟨u,2*v,w,huv.imp id (mul_ne_zero (by norm_num)),?_⟩
    unfold CongruentOne.cover at *
    push_cast at h
    linear_combination h
  · rintro ⟨u,v,w,huv,h⟩
    refine ⟨u,v/2,w,huv.imp id (fun hv => div_ne_zero hv (by norm_num)),?_⟩
    unfold CongruentOne.cover at *
    push_cast
    linear_combination h

end TwistCertificate
#print axioms TwistCertificate.rational_descent

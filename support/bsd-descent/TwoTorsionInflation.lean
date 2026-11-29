import Mathlib

/-! Inflation over the two-division field: the natural two-dimensional
representation over F₂ has trivial H¹ for every subgroup of its linear image. -/

namespace DyadicDescent

private def Rot (p : Equiv.Perm (Fin 3)) := ∀ i, p i ≠ i
private instance (p : Equiv.Perm (Fin 3)) : Decidable (Rot p) := inferInstanceAs (Decidable (∀ i, p i ≠ i))

private theorem conjugate_rot : ∀ p q : Equiv.Perm (Fin 3), Rot p →
    q*p*q⁻¹ = p ∨ q*p*q⁻¹ = p*p := by decide +kernel

private theorem nonrot_square : ∀ p : Equiv.Perm (Fin 3), ¬ Rot p → p*p=1 := by decide +kernel

private theorem nonrot_pair : ∀ p q : Equiv.Perm (Fin 3), ¬ Rot p → ¬ Rot q →
    ¬ Rot (p*q) → p ≠ 1 → q=1 ∨ q=p := by decide +kernel

private theorem nonrot_fixed : ∀ p : Equiv.Perm (Fin 3), p ≠ 1 →
    ∀ i j, p i=i → p j=j → i=j := by decide +kernel

/-- A cocycle that vanishes on the kernel of the action on the three nonzero
points is principal, with a witness in the two-torsion group itself. -/
theorem two_torsion_inflation {G T : Type*} [Group G] [AddCommGroup T] [Finite T]
    (two : ∀ x : T, x+x=0) (v : Fin 3 → T) (inj : Function.Injective v)
    (covers : ∀ x : T, x=0 ∨ ∃ i, x=v i)
    (L : G →* Equiv.Perm (Fin 3)) (act : G → T →+ T)
    (acts : ∀ g i, act g (v i) = v (L g i))
    (mulAct : ∀ g h x, act (g*h) x = act g (act h x))
    (c : G → T) (mul : ∀ g h, c (g*h) = c g + act g (c h))
    (kernel : ∀ k, L k=1 → c k=0) :
    ∃ Q : T, ∀ g, c g = act g Q - Q := by
  classical
  have same (g h : G) (e : L g=L h) (x : T) : act g x=act h x := by
    rcases covers x with rfl | ⟨i,rfl⟩
    · simp
    · rw [acts,acts,e]
  have idAct (g : G) (e : L g=1) (x : T) : act g x=x := by
    rcases covers x with rfl | ⟨i,rfl⟩
    · exact map_zero _
    · rw [acts,e]; rfl
  have equal {f : G → T} (fm : ∀ g h, f (g*h)=f g+act g (f h))
      (fk : ∀ k, L k=1 → f k=0) (g h : G) (e : L g=L h) : f g=f h := by
    have eq := fm h (h⁻¹*g)
    rw [mul_inv_cancel_left,fk (h⁻¹*g) (by simp [e]),map_zero,add_zero] at eq
    exact eq
  by_cases rot : ∃ r, Rot (L r)
  · obtain ⟨r,hr⟩ := rot
    have nofix (x : T) (h : act r x=x) : x=0 := by
      rcases covers x with z | ⟨i,rfl⟩
      · exact z
      · exact False.elim (hr i (inj ((acts r i).symm.trans h)))
    let d : T →+ T := act r - AddMonoidHom.id T
    have di : Function.Injective d := by
      intro a b eq
      have h : d (a-b) = 0 := by rw [map_sub,eq,sub_self]
      exact sub_eq_zero.mp (nofix _ (sub_eq_zero.mp h))
    obtain ⟨Q,hQ⟩ := (Finite.injective_iff_surjective.mp di) (c r)
    let f (g : G) := c g - (act g Q - Q)
    have fm (g h) : f (g*h) = f g+act g (f h) := by simp only [f,mul,mulAct,map_sub]; abel
    have fk (g) (h : L g=1) : f g=0 := by simp [f,kernel g h,idAct g h]
    have fr : f r=0 := sub_eq_zero.mpr hQ.symm
    refine ⟨Q,fun g => sub_eq_zero.mp (show f g=0 from ?_)⟩
    let t := g*r*g⁻¹
    have ft : f t=0 := by
      have lt : L t=L g*L r*(L g)⁻¹ := by simp [t]
      rcases conjugate_rot (L r) (L g) hr with e|e
      · exact (equal fm fk t r (lt.trans e)).trans fr
      · rw [equal fm fk t (r*r) ((lt.trans e).trans (map_mul L r r).symm),fm,fr,map_zero,zero_add]
    have e : act t (f g)=f g := by
      have h := fm t g
      rw [show t*g=g*r by simp [t,mul_assoc],fm,fr,map_zero,add_zero,ft,zero_add] at h
      exact h.symm
    rcases covers (f g) with z|⟨i,hi⟩
    · exact z
    · rw [hi,acts] at e
      have fixed := inj e
      change (L (g*r*g⁻¹)) i=i at fixed
      simp only [map_mul,map_inv,Equiv.Perm.mul_apply] at fixed
      exact False.elim (hr ((L g)⁻¹ i) ((L g).injective (fixed.trans (Equiv.apply_symm_apply (L g) i).symm)))
  · push Not at rot
    by_cases trivial : ∀ g, L g=1
    · exact ⟨0,fun g => by rw [kernel g (trivial g),map_zero,sub_zero]⟩
    push Not at trivial
    obtain ⟨s,hs⟩ := trivial
    have sq : L (s*s)=1 := (map_mul L s s).trans (nonrot_square _ (rot s))
    have fixed (x y : T) (hx : x≠0) (hy : y≠0) (fx : act s x=x) (fy : act s y=y) : x=y := by
      obtain ⟨i,rfl⟩ := (covers x).resolve_left hx
      obtain ⟨j,rfl⟩ := (covers y).resolve_left hy
      exact congrArg v (nonrot_fixed _ hs i j (inj ((acts s i).symm.trans fx)) (inj ((acts s j).symm.trans fy)))
    have find : ∃ Q, c s=act s Q-Q := by
      by_cases z : c s=0
      · exact ⟨0,by simp [z]⟩
      have moves : ∃ i, L s i ≠ i := by
        by_contra! contra
        exact hs (Equiv.ext contra)
      obtain ⟨i,hi⟩ := moves
      let Q := v i
      have hQ : act s Q-Q ≠ 0 := fun h => hi (inj ((acts s i).symm.trans (sub_eq_zero.mp h)))
      have neg (x : T) : -x=x := (eq_neg_of_add_eq_zero_left (two x)).symm
      have fc : act s (c s)=c s := by
        have e := mul s s
        rw [kernel _ sq] at e
        exact (eq_neg_of_add_eq_zero_right e.symm).trans (neg _)
      refine ⟨Q,fixed _ _ z hQ fc ?_⟩
      rw [map_sub,← mulAct,idAct _ sq,sub_eq_add_neg,sub_eq_add_neg,neg,neg,add_comm]
    obtain ⟨Q,hQ⟩ := find
    refine ⟨Q,fun g => ?_⟩
    rcases nonrot_pair (L s) (L g) (rot s) (rot g) (by rw [← map_mul]; exact rot _) hs with h|h
    · rw [kernel g h,idAct g h,sub_self]
    · rw [equal mul kernel g s h,same g s h,hQ]

end DyadicDescent
#print axioms DyadicDescent.two_torsion_inflation

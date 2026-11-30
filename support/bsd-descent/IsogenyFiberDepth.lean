import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Group.Subgroup.Ker

namespace DyadicDescent

/-- Exact divisibility at depth n+1 is equivalent to one dual-kernel correction
lying in the depth-n image of the forward isogeny. -/
theorem isogeny_fiber_depth_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (double : ∀ x, g (f x)=2 • x)
    (w : B) (n : ℕ) :
    (∃ x : A, (2^(n+1) : ℕ) • x=g w) ↔
      ∃ d : g.ker, ∃ x : A, w+d.val=(2^n : ℕ) • f x := by
  have comp (x : A) : g ((2^n : ℕ) • f x)=(2^(n+1) : ℕ) • x := by
    rw [map_nsmul,double,pow_succ,mul_smul]
  constructor
  · rintro ⟨x,hx⟩
    have mem : (2^n : ℕ) • f x-w ∈ g.ker := by
      change g (_-w)=0
      rw [map_sub,comp,hx,sub_self]
    exact ⟨⟨_,mem⟩,x,by simp [add_comm w]⟩
  · rintro ⟨d,x,eq⟩
    refine ⟨x,?_⟩
    rw [←comp,←eq,map_add,show g d.val=0 from d.property,add_zero]

end DyadicDescent
#print axioms DyadicDescent.isogeny_fiber_depth_iff

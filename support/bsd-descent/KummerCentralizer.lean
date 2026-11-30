import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! An explicit scalar bound for endomorphisms of a full rank-two Kummer image. -/

namespace DyadicDescent

theorem scalar_after_transvections {n : ℕ} (t : ZMod n)
    (f : (ZMod n × ZMod n) →+ (ZMod n × ZMod n))
    (upper : ∀ x y, f (x+t*y,y)=((f (x,y)).1+t*(f (x,y)).2,(f (x,y)).2))
    (lower : ∀ x y, f (x,y+t*x)=((f (x,y)).1,(f (x,y)).2+t*(f (x,y)).1)) :
    ∃ a : ZMod n, ∀ P, t • f P = (t*a) • P := by
  let e : ZMod n × ZMod n := (1,0)
  let v : ZMod n × ZMod n := (0,1)
  have coord (x y : ZMod n) : f (x,y)=x • f e+y • f v := by
    have p : (x,y)=x • e + y • v := by ext <;> simp [e,v]
    rw [p,map_add,ZMod.map_smul,ZMod.map_smul]
  have h := upper 0 1
  have l := lower 1 0
  simp only [zero_add,mul_one] at h l
  change f (t,1)=((f v).1+t*(f v).2,(f v).2) at h
  change f (1,t)=((f e).1,(f e).2+t*(f e).1) at l
  rw [coord,one_smul] at h l
  have A := congrArg Prod.fst h
  have B := congrArg Prod.snd h
  have C := congrArg Prod.fst l
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at A B C
  refine ⟨(f e).1,?_⟩
  rintro ⟨x,y⟩
  rw [coord]
  apply Prod.ext
  · change t*(x*(f e).1+y*(f v).1)=t*(f e).1*x
    linear_combination y*C
  · change t*(x*(f e).2+y*(f v).2)=t*(f e).1*y
    linear_combination x*B-y*A

end DyadicDescent
#print axioms DyadicDescent.scalar_after_transvections

import QuarticTangents
import Mathlib.Tactic.Abel
namespace DyadicDescent

/-- A fixed-root action multiplies by its sign. An action interchanging the
two descent roots also exchanges a radical with its complementary radical. -/
def actOnTangentRadical {F : Type*} [Field F] (m B sign : F) (swap : Bool) (v : F) : F :=
  if swap then sign*(B*m/v) else sign*v

/-- The extra sign is exactly the action on sqrt(b) when the second automorphism
interchanges the descent roots. This is the twisted cocycle identity. -/
theorem tangent_radical_composition {F : Type*} [Field F] (g : F ≃+* F)
    (m B e f v : F) (i j : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (he : e^2=1) (gm : g m=m) (gf : g f=f) (gv : g v=actOnTangentRadical m B e i v) :
    g (actOnTangentRadical m B f j v) =
    actOnTangentRadical m B (e*f*(if j then g B/B else 1)) (xor i j) v := by
  have ne : e ≠ 0 := by rintro rfl; simp at he
  cases i <;> cases j <;> simp [actOnTangentRadical,map_div₀,gm,gf,gv] <;> field_simp <;>
    ring_nf <;> simp [he]

/-- For each automorphism the two radical equations determine its sign uniquely. -/
theorem tangent_radical_unique_sign {F : Type*} [Field F] (g : F ≃+* F)
    (m B v : F) (swap : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (radical : if swap then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2) :
    ∃! e : F, e^2=1 ∧ g v=actOnTangentRadical m B e swap v := by
  let q := if swap then B*m/v else v
  have nq : q ≠ 0 := by cases swap <;> simp [q,nB,nm,nv]
  have square : (g v)^2=q^2 := by
    cases swap with
    | false => simpa [q] using radical
    | true =>
      simp only [if_true,map_pow] at radical
      dsimp [q]
      field_simp
      linear_combination radical
  have eval (e : F) : actOnTangentRadical m B e swap v=e*q := by cases swap <;> rfl
  refine ⟨g v/q,⟨?_,by rw [eval,div_mul_cancel₀ _ nq]⟩,?_⟩
  · rw [div_pow,square,div_self (pow_ne_zero _ nq)]
  · rintro f ⟨_,hf⟩
    rw [eval] at hf
    exact (eq_div_iff nq).mpr hf.symm

/-- The label over the descent splitting field supplies the radical equations for both signs of t. -/
theorem split_tangent_unique_sign {F : Type*} [Field F] (g : F ≃+* F)
    (b t X Y Z c B v : F) (swap : Bool)
    (sb : g b=b) (sX : g X=X) (sZ : g Z=Z) (sc : g c=c)
    (st : g t=if swap then -t else t) (base : X^2=4*b*Y^2+t^2*Z^2)
    (rt : v^2=b*(X+t*Z)*c) (rb : B^2=b)
    (nv : v ≠ 0) (nB : B ≠ 0) (nm : 2*b*Y*c ≠ 0) :
    ∃! e : F, e^2=1 ∧ g v=actOnTangentRadical (2*b*Y*c) B e swap v := by
  apply tangent_radical_unique_sign _ _ _ _ _ nm nB nv
  cases swap with
  | false => simp [rt,sb,sX,sZ,sc,st]
  | true =>
    simp only [if_true] at st ⊢
    rw [rt,rb]
    exact split_tangent_label_norm g b t X Y Z c sb st sX sZ sc base


/-- Interpret the two radical signs in a two-torsion module with basis T,U.
The action fixes T and may exchange U with U+T. -/
theorem tangent_signs_to_twotorsion {A : Type*} [AddCommGroup A]
    (g : A →+ A) (T U : A) (twoT : T+T=0) (twoU : U+U=0)
    (e f i j beta : Bool) (gt : g T=T) (gu : g U=U+(if beta then T else 0)) :
    (if xor (xor e f) (beta && j) then T else 0) + (if xor i j then U else 0) =
    ((if e then T else 0)+(if i then U else 0)) +
      g ((if f then T else 0)+(if j then U else 0)) := by
  have bit (P : A) (two : P+P=0) (a b : Bool) :
      (if xor a b then P else 0)=(if a then P else 0)+(if b then P else 0) := by
    cases a <;> cases b <;> simp [two]
  have gT : g (if f then T else 0)=(if f then T else 0) := by cases f <;> simp [gt]
  have gU : g (if j then U else 0)=(if j then U else 0)+(if beta && j then T else 0) := by
    cases j <;> simp [gu]
  rw [bit T twoT,bit T twoT,bit U twoU,map_add,gT,gU]
  abel

end DyadicDescent
#print axioms DyadicDescent.tangent_radical_composition
#print axioms DyadicDescent.split_tangent_unique_sign
#print axioms DyadicDescent.tangent_signs_to_twotorsion

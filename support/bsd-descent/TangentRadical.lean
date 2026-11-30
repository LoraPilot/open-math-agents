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


/-- Read a sign from the action on one nonzero radical. -/
def tangentActionSign {F : Type*} [Field F] (g : F ≃+* F) (m B v : F) (swap : Bool) : F :=
  g v / (if swap then B*m/v else v)

theorem tangentActionSign_spec {F : Type*} [Field F] (g : F ≃+* F)
    (m B v : F) (swap : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) :
    g v=actOnTangentRadical m B (tangentActionSign g m B v swap) swap v := by
  cases swap <;> simp [actOnTangentRadical,tangentActionSign,nB,nm,nv]

theorem tangentActionSign_sq {F : Type*} [Field F] (m B v : F)
    (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (k : F ≃+* F) (l : Bool)
    (hr : if l then v^2*k (v^2)=B^2*m^2 else k (v^2)=v^2) :
    (tangentActionSign k m B v l)^2=1 := by
  obtain ⟨e,⟨es,ev⟩,_⟩ := tangent_radical_unique_sign k m B v l nm nB nv hr
  have eq : tangentActionSign k m B v l=e := by
    cases l <;> simpa [tangentActionSign,actOnTangentRadical,div_eq_iff,nm,nB,nv] using ev
  rwa [eq]

theorem tangentActionSign_mul {F : Type*} [Field F] (g h : F ≃+* F)
    (m B v : F) (i j : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (gm : g m=m)
    (hg : if i then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2)
    (hh : if j then v^2*h (v^2)=B^2*m^2 else h (v^2)=v^2) :
    tangentActionSign (h.trans g) m B v (xor i j)=
      tangentActionSign g m B v i*tangentActionSign h m B v j*(if j then g B/B else 1) := by
  have fixed : g (tangentActionSign h m B v j)=tangentActionSign h m B v j := by
    have sign := sq_eq_sq_iff_eq_or_eq_neg.mp ((tangentActionSign_sq m B v nm nB nv h j hh).trans (one_pow 2).symm)
    rcases sign with pos|neg <;> simp [*]
  have comp := tangent_radical_composition g m B _ _ v i j nm nB nv (tangentActionSign_sq m B v nm nB nv g i hg) gm fixed
    (tangentActionSign_spec g m B v i nm nB nv)
  rw [←tangentActionSign_spec h m B v j nm nB nv] at comp
  unfold tangentActionSign
  change g (h v)/(if xor i j then B*m/v else v)=_
  apply (div_eq_iff (by cases xor i j <;> simp [nB,nm,nv])).mpr
  cases i <;> cases j <;> simpa [actOnTangentRadical,tangentActionSign] using comp


/-- Encode a radical sign as the coefficient of the rational two-torsion point. -/
noncomputable def radicalMinus {F : Type*} [Field F] (e : F) : Bool := by
  classical
  exact decide (e = -1)

private theorem radicalMinus_product {F : Type*} [Field F] [CharZero F] (e f d : F)
    (he : e^2=1) (hf : f^2=1) (hd : d^2=1) (j : Bool) :
    radicalMinus (e*f*(if j then d else 1)) =
      xor (xor (radicalMinus e) (radicalMinus f)) ((radicalMinus d) && j) := by
  have sign (x : F) (h : x^2=1) := sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)
  rcases sign e he with rfl|rfl <;> rcases sign f hf with rfl|rfl <;>
    rcases sign d hd with rfl|rfl <;> cases j <;> norm_num [radicalMinus]

/-- Convert the computed signs of two automorphisms to the additive cocycle equation. -/
theorem tangent_radical_point_cocycle {F A : Type*} [Field F] [CharZero F] [AddCommGroup A]
    (g h : F ≃+* F) (G : A →+ A) (T U : A) (twoT : T+T=0) (twoU : U+U=0)
    (m B v : F) (i j : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (gm : g m=m) (gb : g (B^2)=B^2) (gt : G T=T)
    (gu : G U=U+(if radicalMinus (g B/B) then T else 0))
    (hg : if i then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2)
    (hh : if j then v^2*h (v^2)=B^2*m^2 else h (v^2)=v^2) :
    let P := fun (k : F ≃+* F) (l : Bool) =>
      (if radicalMinus (tangentActionSign k m B v l) then T else 0)+(if l then U else 0)
    P (h.trans g) (xor i j)=P g i+G (P h j) := by
  dsimp only
  have ratio : (g B/B)^2=1 := by rw [div_pow,←map_pow,gb,div_self (pow_ne_zero _ nB)]
  rw [tangentActionSign_mul g h m B v i j nm nB nv gm hg hh,
    radicalMinus_product _ _ _ (tangentActionSign_sq m B v nm nB nv g i hg) (tangentActionSign_sq m B v nm nB nv h j hh) ratio]
  exact tangent_signs_to_twotorsion G T U twoT twoU _ _ i j _ gt gu

end DyadicDescent
#print axioms DyadicDescent.tangent_radical_composition
#print axioms DyadicDescent.split_tangent_unique_sign
#print axioms DyadicDescent.tangent_signs_to_twotorsion
#print axioms DyadicDescent.tangentActionSign_mul
#print axioms DyadicDescent.tangent_radical_point_cocycle

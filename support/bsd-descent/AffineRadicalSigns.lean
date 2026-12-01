import TangentLocalPreimage
import TangentRadical

namespace DyadicDescent

/-- The normalization and its conjugate determine the two signs entering the local point law. -/
theorem affine_radical_signs {F : Type*} [Field F] [CharZero F] (g : F ≃+* F)
    (t u m B v : F) (L : F → F) (i : Bool)
    (nm : m ≠ 0) (nb : B ≠ 0) (nv : v ≠ 0)
    (gt : g t=if i then -t else t) (gu : g u=u)
    (equiv : g (L t)=L (g t)) (norm : L t*L (-t)*m= -1)
    (rad : if i then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2) :
    let k := v*L t
    let p := t*u
    let e := radicalMinus (tangentActionSign g m B v i)
    g p=(if i then -p else p) ∧
    g k=(if i then (if e then B/k else -(B/k)) else (if e then -k else k)) := by
  intro k p e
  have nl : L t ≠ 0 := by
    intro h
    simpa [h] using norm
  have mapped : if i then L t*g (L t)*m= -1 else g (L t)=L t := by
    cases i with
    | false => simpa [gt] using equiv
    | true => simpa [equiv,gt] using norm
  have action := local_tangent_radical_action g m B v (L t) (tangentActionSign g m B v i)
    i nv nl (tangentActionSign_spec g m B v i nm nb nv) mapped
  have signs := sq_eq_sq_iff_eq_or_eq_neg.mp
    ((tangentActionSign_sq m B v nm nb nv g i rad).trans (one_pow 2).symm)
  constructor
  · cases i <;> simp [p,gt,gu]
  · rcases signs with sign|sign
    · have he : e = false := by
        change radicalMinus (tangentActionSign g m B v i) = false
        rw [sign]
        norm_num [radicalMinus]
      rw [he]
      cases i <;> simpa [k,sign,neg_div] using action
    · have he : e = true := by
        change radicalMinus (tangentActionSign g m B v i) = true
        rw [sign]
        simp [radicalMinus]
      rw [he]
      cases i <;> simpa [k,sign,neg_div] using action

end DyadicDescent
#print axioms DyadicDescent.affine_radical_signs

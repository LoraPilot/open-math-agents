import TangentGaloisCochain
namespace DyadicDescent
open scoped Classical

/-- Multiplying the twist by q² changes the tangent sign by the character of q. -/
theorem tangent_sign_change_twist {F : Type*} [Field F] (g : F ≃+* F)
    (m B v q : F) (i : Bool) (nB : B ≠ 0) (nq : q ≠ 0) (nv : v ≠ 0) (nm : m ≠ 0) :
    tangentActionSign g (m*q^2) B (q*v) i=(g q/q)*tangentActionSign g m B v i := by
  cases i <;> simp only [tangentActionSign,if_true,if_false,Bool.false_eq_true,map_mul] <;>
    field_simp

/-- Two twists of the same quartic differ by the quadratic cochain of their ratio. -/
theorem tangent_cochain_change_twist {K L A : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup A] (g : L ≃ₐ[K] L) (t m B v q : L) (T U : A)
    (two : T+T=0) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (nq : q ≠ 0)
    (fixed : g (q^2)=q^2)
    (hr : if decide (g t ≠ t) then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2) :
    tangentGaloisCochain t (m*q^2) B (q*v) T U g =
      tangentGaloisCochain t m B v T U g+(if g q=q then 0 else T) := by
  let i := decide (g t ≠ t)
  have ratio : (g q/q)^2=1 := by rw [div_pow,←map_pow,fixed,div_self (pow_ne_zero _ nq)]
  have sign := tangentActionSign_sq m B v nm nB nv g.toRingEquiv i hr
  have flip (d e : L) (hd : d^2=1) (he : e^2=1) :
      (if radicalMinus (d*e) then T else 0) =
      (if radicalMinus e then T else 0)+(if radicalMinus d then T else 0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans (one_pow 2).symm) with rfl|rfl <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm) with rfl|rfl <;>
      norm_num [radicalMinus,two]
  have bit : (if radicalMinus (g q/q) then T else 0) = (if g q=q then 0 else T) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (g q)^2=q^2 by rw [←map_pow,fixed]) with pos|neg
    · norm_num [pos,radicalMinus,nq]
    · simp [neg,radicalMinus,nq,neg_ne_self.mpr nq]
  simp only [tangentGaloisCochain]
  rw [tangent_sign_change_twist g.toRingEquiv m B v q i nB nq nv nm ,show g.toRingEquiv q = g q from rfl,flip _ _ ratio sign,bit]
  abel
end DyadicDescent
#print axioms DyadicDescent.tangent_cochain_change_twist

import TangentTwistDifference
import TangentIsogenousCocycle

/-! Complementary twists give cochains differing by a two-torsion coboundary. -/

namespace DyadicDescent
open scoped Classical

theorem complementary_tangent_coboundary {K L A : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup A] (g : L ≃ₐ[K] L) (ρ : A →+ A) (t m B v c : L)
    (T U : A) (two : T+T=0) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0) (nc : c ≠ 0)
    (gc : g c=c) (square : g (B^2)=B^2)
    (action : ρ U=U+(if radicalMinus (g B/B) then T else 0))
    (hr : if decide (g t ≠ t) then v^2*g (v^2)=B^2*m^2 else g (v^2)=v^2) :
    tangentGaloisCochain t (m*(B/c)^2) B ((B/c)*v) T U g =
      tangentGaloisCochain t m B v T U g+(ρ U-U) := by
  have fixed : g ((B/c)^2)=(B/c)^2 := by rw [div_pow,map_div₀,square,map_pow,gc]
  rw [tangent_cochain_change_twist g t m B v (B/c) T U two nm nB nv (div_ne_zero nB nc) fixed hr]
  apply congrArg (_ + ·)
  rw [action,map_div₀,gc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (g B)^2=B^2 by rw [←map_pow,square]) with h|h
  · norm_num [h,nB,radicalMinus]
  · have nq := div_ne_zero nB nc
    simp [h,neg_div,nB,nq,neg_ne_self.mpr nq,radicalMinus]

end DyadicDescent
#print axioms DyadicDescent.complementary_tangent_coboundary

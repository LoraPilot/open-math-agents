import SplitQuarticTranslation

/-! Explicit translation of a soluble dual quartic to the opposite valuation parity at seven. -/
namespace DyadicDescent

theorem seven_dual_translate {K : Type} [Field K] [CharZero K] (t r : K)
    (root : t^3+t^2-2*t-1 = 0) (nr : r ≠ 0) :
    let a := 3*t+1
    let b := 3*t^2+2*t-2
    let d := (t-2)*(t+1)
    LocallySolubleQuartic K (-2*a) (a^2-4*b) r →
      LocallySolubleQuartic K (-2*a) (a^2-4*b) (r*d) := by
  intro a b d sol
  let p := 4*d
  let q := 4*(-a-d)
  have sum : p+q = -4*a := by dsimp [p,q]; ring
  have prod : p*q = 16*b := by
    dsimp [p,q,d,a,b]
    linear_combination -16*t*root
  have factor (k u v : K) :
      k^2*u^4-2*(-2*a)*k*u^2*v^2+((-2*a)^2-4*(a^2-4*b))*v^4 =
        (k*u^2-p*v^2)*(k*u^2-q*v^2) := by
    linear_combination k*u^2*v^2*sum - v^4*prod
  obtain ⟨u,v,w,n,h⟩ := sol
  change r*w^2 = _ at h
  obtain ⟨U,V,W,N,H⟩ := split_quartic_translate p q r nr u v w n (h.trans (factor r u v))
  apply (locallySolubleQuartic_mul_square (-2*a) (a^2-4*b) (r*d) 2 (by norm_num)).mp
  have scale : r*d*2^2 = r*p := by dsimp [p]; ring
  rw [scale]
  exact ⟨U,V,W,N,H.trans (factor _ _ _).symm⟩

end DyadicDescent
#print axioms DyadicDescent.seven_dual_translate

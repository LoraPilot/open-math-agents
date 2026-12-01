import UniformIsogenyFiberDepth
import FiniteIsogenyShaKernel

namespace DyadicDescent
open NumberField IsDedekindDomain

/-- The number-field squareclass bound makes the kernel correction uniform in depth. -/
theorem uniform_sha_isogeny_depth {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (w : (descentModel (-2*a) (a^2-4*b)).tateShafarevich) :
    (∀ n : ℕ, ∃ x, (2^(n+1) : ℕ) • x = descentDualShaHom a b hb hd w) ↔
      ∃ d : (descentDualShaHom a b hb hd).ker, ∀ n : ℕ, ∃ x,
        w+d.val=(2^n : ℕ) • descentShaHom a b hb hd x := by
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  letI : Finite (descentDualShaHom a b hb hd).ker := by
    rw [dual_sha_kernel_eq_second a b hb hd hd']
    exact finite_forward_sha_kernel (-2*a) (a^2-4*b) hd hd'
  exact uniform_isogeny_fiber_depth _ _ (descent_dual_after_forward a b hb hd) w

end DyadicDescent
#print axioms DyadicDescent.uniform_sha_isogeny_depth

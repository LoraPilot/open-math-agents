import SquareDivisionField
import QuarticShaMembership

/-! Orient the split descent so the tower begins in the forward kernel. -/

namespace DyadicDescent
open WeierstrassCurve

theorem split_kernel_tower_of_rational_tower (E : Affine ℚ) [E.IsElliptic]
    (s : ℕ → E.tateShafarevich) (nz : s 0 ≠ 0) (bot : (2 : ℕ) • s 0 = 0)
    (step : ∀ i, (2 : ℕ) • s (i+1) = s i) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (a b : K)
      (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (S : ℕ → (descentModel a b).tateShafarevich),
      IsSquare b ∧ IsSquare (a^2-4*b) ∧ S 0 ≠ 0 ∧
      descentShaHom a b hb hd (S 0) = 0 ∧ (∀ i, (2 : ℕ) • S (i+1) = S i) ∧
      PersistentQuartic a b S := by
  obtain ⟨K,_,_,_,a,b,_,hb,hd,sq,dsq,t,nt,ht,half⟩ :=
    square_division_field_tower E s nz bot step
  let f := descentShaHom a b hb hd
  by_cases kill : f (t 0) = 0
  · exact ⟨K,_,_,a,b,hb,hd,t,sq,dsq,nt,kill,half,
      quartic_of_kernel_tower a b hb hd t nt kill half⟩
  · have disc : (-2*a)^2-4*(a^2-4*b) = 16*b := by ring
    have nd : (-2*a)^2-4*(a^2-4*b) ≠ 0 := disc.trans_ne (mul_ne_zero (by norm_num) hb)
    have square : IsSquare ((-2*a)^2-4*(a^2-4*b)) := by
      obtain ⟨v,hv⟩ := sq
      exact ⟨4*v,by rw [disc,hv]; ring⟩
    have k : descentShaHom _ _ hd nd (f (t 0)) = 0 := by
      change f (t 0) ∈ (descentShaHom _ _ hd nd).ker
      rw [←dual_sha_kernel_eq_second a b hb hd nd]
      exact (descent_dual_after_forward a b hb hd _).trans ht
    have h (i : ℕ) : (2 : ℕ) • f (t (i+1)) = f (t i) :=
      (map_nsmul f _ _).symm.trans (congrArg f (half i))
    exact ⟨K,_,_,-2*a,a^2-4*b,hd,nd,fun i => f (t i),dsq,square,kill,k,h,
      quartic_of_kernel_tower _ _ hd nd _ kill k h⟩

/-- Factor the quartic into two quadrics with a common squareclass parameter,
including points where either factor vanishes. -/
theorem split_quartic_iff_two_quadrics {K V : Type} [Field K] [Field V] [Algebra K V]
    (a B r : K) (nr : r ≠ 0) :
    let j := algebraMap K V
    LocallySolubleQuartic V a (B^2) r ↔
      ∃ d u v x y : V, d ≠ 0 ∧ (u ≠ 0 ∨ v ≠ 0) ∧
        j r*u^2-(j a+2*j B)*v^2=d*x^2 ∧
        j r*u^2-(j a-2*j B)*v^2=j r*d*y^2 := by
  intro j
  let F (u v : V) := j r*u^2-(j a+2*j B)*v^2
  let G (u v : V) := j r*u^2-(j a-2*j B)*v^2
  have fac (u v : V) : F u v*G u v=(j r)^2*u^4-2*j a*j r*u^2*v^2+
      ((j a)^2-4*j (B^2))*v^4 := by dsimp [F,G]; rw [map_pow]; ring
  have rr := (map_ne_zero j).mpr nr
  constructor
  · rintro ⟨u,v,w,uv,eq⟩
    have prod : j r*w^2=F u v*G u v := eq.trans (fac u v).symm
    by_cases hf : F u v=0
    · by_cases hg : G u v=0
      · exact ⟨1,u,v,0,0,one_ne_zero,uv,by simpa using hf,by simpa using hg⟩
      · exact ⟨G u v/j r,u,v,0,1,div_ne_zero hg rr,uv,by simpa using hf,
          by change G u v=_; field_simp⟩
    · refine ⟨F u v,u,v,1,w/F u v,hf,uv,by simp [F],?_⟩
      change G u v=_
      field_simp [hf]
      linear_combination -prod
  · rintro ⟨d,u,v,x,y,_,uv,hx,hy⟩
    refine ⟨u,v,d*x*y,uv,?_⟩
    change j r*(d*x*y)^2=_
    rw [←fac,show F u v=_ from hx,show G u v=_ from hy]
    ring

end DyadicDescent
#print axioms DyadicDescent.split_kernel_tower_of_rational_tower
#print axioms DyadicDescent.split_quartic_iff_two_quadrics

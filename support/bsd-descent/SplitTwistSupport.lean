import SplitTwistNorms
import QuarticValuation

/-! Translating to the second root bounds the prime support of the twist label. -/
namespace DyadicDescent

theorem square_valuation_of_split_twist {K V : Type} {Γ : Type*} [Field K] [Field V]
    [CharZero V] [Algebra K V] [LinearOrderedCommGroupWithZero Γ] (ν : Valuation V Γ)
    (a B r d : K) (nr : r ≠ 0) (nd : d ≠ 0) (sol : SolubleSplitTwist V a B r d) :
    let f := algebraMap K V
    let e := f a+2*f B
    let c := 4*f B
    ν (e+c) ≤ 1 → ν (e*c)=1 → IsSquare (ν (f d)) := by
  intro f e c ha hb
  obtain ⟨u,v,x,y,uv,hx,hy⟩ := sol
  change f r*u^2-e*v^2=f d*x^2 at hx
  change f r*u^2-(f a-2*f B)*v^2=f r*f d*y^2 at hy
  apply square_valuation_of_quartic ν (e+c) (e*c) (f d) ha hb ((map_ne_zero f).mpr nd)
  have valid : x ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have zero : u=0 := by simpa [(map_ne_zero f).mpr nr] using hx
    simp [zero] at uv
  refine ⟨x,v,f r*u*y,valid,?_⟩
  have h1 : f d*x^2+e*v^2=f r*u^2 := by linear_combination -hx
  have h2 : f d*x^2+c*v^2=f r*f d*y^2 := by
    dsimp [e,c] at *
    linear_combination hy-hx
  have prod := congrArg₂ (· * ·) h1 h2
  linear_combination -prod

open scoped WithZero in
open NumberField IsDedekindDomain in
theorem even_order_of_split_twist {K : Type} [Field K] [NumberField K]
    (a B r d : K) (nr : r ≠ 0) (nd : d ≠ 0) (p : HeightOneSpectrum (𝓞 K))
    (ha : p.valuation K ((a+2*B)+4*B) ≤ 1) (hb : p.valuation K ((a+2*B)*(4*B))=1)
    (sol : SolubleSplitTwist (p.adicCompletion K) a B r d) :
    Even (WithZero.log (p.valuation K d)) := by
  let V := p.adicCompletion K
  let f := algebraMap K V
  let ν : Valuation V ℤᵐ⁰ := Valued.v
  let : CharZero V := Algebra.charZero_of_charZero K _
  have agree (x : K) : ν (f x)=p.valuation K x := p.valuedAdicCompletion_eq_valuation' x
  have h := square_valuation_of_split_twist ν a B r d nr nd sol
    (by simpa [f,map_ofNat] using (agree _).trans_le ha)
    (by simpa [f,map_ofNat] using (agree _).trans hb)
  change IsSquare (ν (f d)) at h
  rw [agree] at h
  obtain ⟨s,hs⟩ := h
  have ns : s ≠ 0 := by rintro rfl; exact nd (by simpa using hs)
  exact ⟨WithZero.log s,by rw [hs,WithZero.log_mul ns ns]⟩

end DyadicDescent
#print axioms DyadicDescent.even_order_of_split_twist

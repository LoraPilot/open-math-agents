import ConductorSevenUnitResidue
import QuarticCongruence
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Primitive local reduction for the conductor-seven forward quartic. -/
noncomputable section
namespace DyadicDescent
open Polynomial
private abbrev P := (ZMod 7)[X]
private abbrev I : Ideal P := Ideal.span {X^3}
private abbrev m := Ideal.Quotient.mk I

/-- A reduction sending the cubic generator to 2+X obstructs the unit label t+1. -/
theorem seven_local_unit_exclusion {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* P ⧸ I)
    (t : R) (root : q t = m (2+X)) (unit : IsUnit (t+1)) :
    ¬ LocallySolubleQuartic F (algebraMap R F (3*t+1))
      (algebraMap R F (3*t^2+2*t-2)) (algebraMap R F (t+1)) := by
  intro sol
  obtain ⟨U,V,W,chart,h⟩ := unit_quartic_congruence ν ints q _ _ _ unit sol
  have rep (z : P ⧸ I) : ∃ f : P, m f = z ∧ (z = 1 → f.eval 0 ≠ 0) := by
    by_cases hz : z = 1
    · exact ⟨1,by simp [hz],fun _ => by rw [Polynomial.eval_one]; decide⟩
    · obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨f,hf,fun e => (hz e).elim⟩
  obtain ⟨u,hu,pu⟩ := rep U
  obtain ⟨v,hv,pv⟩ := rep V
  obtain ⟨w,hw,_⟩ := rep W
  apply seven_unit_no_primitive_residue u v w (chart.imp pu pv)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change m _ = 0
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,root] at h
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hu,hv,hw] at h ⊢
  have seven : (7 : P ⧸ I) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (m.comp (Polynomial.C : ZMod 7 →+* P)) (by decide : (7 : ZMod 7) = 0)
  linear_combination h + (-2*(m X+3)*U^2*V^2-(m X^2+2*m X+1)*V^4)*seven

end DyadicDescent
#print axioms DyadicDescent.seven_local_unit_exclusion

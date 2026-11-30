import PairingDepth
import UniversalTwoTest

/-! Pointwise dyadic witnesses for the nonzero classes of Sha[2] suffice for
the registered cardinality stabilization, with no uniformity input. -/

namespace DyadicDescent
open WeierstrassCurve

theorem stabilization_of_pairing_witnesses (E : Affine ℚ) [E.IsElliptic]
    {B C : Type*} [AddCommGroup B] [AddCommGroup C] (p : E.tateShafarevich →+ B →+ C)
    (detect : ∀ x : E.tateShafarevich, 2 • x = 0 → x ≠ 0 →
      ∃ (d : ℕ) (y : B), (2^d : ℕ) • y = 0 ∧ p x y ≠ 0) :
    ∃ N, ∀ n ≥ N, Nat.card (DyadicLayer E n) ≠ 0 ∧
      Nat.card (DyadicLayer E (n+1)) = Nat.card (DyadicLayer E n) := by
  classical
  let S := {x : E.tateShafarevich // 2 • x = 0}
  have : Finite S := OMA.solution E
  let d (x : S) := if h : x.val ≠ 0 then (detect x.val x.property h).choose else 0
  obtain ⟨N,hN⟩ := (Set.finite_range d).bddAbove
  have uniform (x : E.tateShafarevich) (hx : 2 • x = 0) (nz : x ≠ 0) :
      ∃ y : B, (2^N : ℕ) • y = 0 ∧ p x y ≠ 0 := by
    obtain ⟨y,hy,hit⟩ := (detect x hx nz).choose_spec
    have le := hN (Set.mem_range_self (f := d) (⟨x,hx⟩ : S))
    simp only [d, dif_pos nz] at le
    exact ⟨y, OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.pow_smul_eq_zero_of_le le hy, hit⟩
  refine ⟨N, fun n hn => ?_⟩
  have eq : DyadicLayer E (n+1) = DyadicLayer E n := by
    ext a
    exact pairing_stabilizes_dyadic_torsion p N uniform n hn a
  have : Finite (DyadicLayer E n) := Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite (Set.finite_coe_iff.mp (OMA.solution E)) n)
  exact ⟨Nat.card_pos.ne', congrArg (fun H : AddSubgroup E.tateShafarevich => Nat.card H) eq⟩

end DyadicDescent
#print axioms DyadicDescent.stabilization_of_pairing_witnesses

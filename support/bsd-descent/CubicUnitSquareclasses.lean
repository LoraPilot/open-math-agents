import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

/-! Cubic integer units have at most eight squareclasses. -/
namespace DyadicDescent
open NumberField NumberField.Units
open scoped BigOperators

theorem cubic_unit_squareclass_bound (K : Type*) [Field K] [NumberField K]
    (degree : Module.finrank ℚ K = 3) :
    let S := (powMonoidHom (α := (𝓞 K)ˣ) 2).range
    Finite ((𝓞 K)ˣ ⧸ S) ∧ Nat.card ((𝓞 K)ˣ ⧸ S) ≤ 8 := by
  intro S
  let q := QuotientGroup.mk' S
  have sq (x : (𝓞 K)ˣ) : q x ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let rep (p : torsion K × (Fin (rank K) → Fin 2)) :=
    q (p.1 : (𝓞 K)ˣ) * ∏ i, q (fundSystem K i) ^ (p.2 i).val
  have onto : Function.Surjective rep := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective S y
    obtain ⟨⟨ζ,e⟩,hx⟩ := (exist_unique_eq_mul_prod K x).exists
    let bits (i : Fin (rank K)) : Fin 2 := ⟨((e i)%2).toNat,by omega⟩
    refine ⟨(ζ,bits),?_⟩
    change _ = q x
    rw [hx,map_mul,map_prod]
    dsimp only [rep,Prod.fst,Prod.snd]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [map_zpow]
    have decomp : e i = ((bits i).val : ℤ) + 2*(e i/2) := by dsimp [bits]; omega
    conv_rhs => rw [decomp,zpow_add]
    rw [zpow_mul (q (fundSystem K i)) (2 : ℤ) (e i / 2)]
    simp [sq] <;> exact (mul_one (q (fundSystem K i) ^ (bits i).val)).symm
  have size := Nat.card_le_card_of_surjective rep onto
  refine ⟨Finite.of_surjective rep onto,le_trans size ?_⟩
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_fin,← torsionOrder,
    torsionOrder_eq_two_of_odd_finrank (by rw [degree]; decide)]
  have count := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [← count] at degree
  have bound : rank K ≤ 2 := by
    rw [rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  calc
    _ ≤ 2 * 2^2 := by gcongr <;> decide
    _ = _ := by decide

end DyadicDescent
#print axioms DyadicDescent.cubic_unit_squareclass_bound

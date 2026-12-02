import PrincipalCocycle
import RelativeCompletionPlaces
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace DyadicDescent
open NumberField ContinuousCohomology DescentPrincipal

private theorem arch_card {F : Type} [Field F] [CharZero F] (v : InfinitePlace F) :
    Nat.card (Field.absoluteGaloisGroup v.Completion) ∣ 2 := by
  let V := v.Completion
  have rank : Module.finrank V (AlgebraicClosure V) = 2 ∨
      Module.finrank V (AlgebraicClosure V) = 1 := by
    rcases v.isReal_or_isComplex with hv | hv
    · left
      let : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
      let f := InfinitePlace.Completion.ringEquivRealOfIsReal hv
      let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure V) ℂ f
      exact (Algebra.finrank_eq_of_equiv_equiv f e
        (IsAlgClosure.equivOfEquiv_comp_algebraMap _ _ f).symm).trans Complex.finrank_real_complex
    · right
      let f := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
      let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure V) ℂ f
      exact (Algebra.finrank_eq_of_equiv_equiv f e
        (IsAlgClosure.equivOfEquiv_comp_algebraMap _ _ f).symm).trans (Module.finrank_self ℂ)
  have : FiniteDimensional V (AlgebraicClosure V) := Module.finite_of_finrank_pos (by rcases rank with h|h <;> omega)
  let : CharZero V := Algebra.charZero_of_charZero F _
  let : IsGalois V (AlgebraicClosure V) := IsGalois.mk
  change Nat.card (AlgebraicClosure V ≃ₐ[V] AlgebraicClosure V) ∣ 2
  rw [IsGalois.card_aut_eq_finrank]
  rcases rank with h|h <;> simp [h]

private theorem card_kills_h1 {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype G] (X : TopRep.{0} ℤ G) (x : continuousCohomology 1 X) :
    Fintype.card G • x = 0 := by
  obtain ⟨z,rfl⟩ := π_one_surjective X x
  rw [← map_nsmul]
  let d := inhom X z
  apply π_eq_zero_of_inhom _ (-(∑ g, d g))
  intro g
  have eq := Equiv.sum_comp (Equiv.mulLeft g) d
  change ∑ h, d (g*h) = ∑ h, d h at eq
  simp only [d,inhom_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at eq
  have mult : inhom X (Fintype.card G • z) g = Fintype.card G • d g := by
    unfold d inhom
    rw [map_nsmul]; rfl
  rw [mult,map_neg,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  exact eq_sub_of_add_eq eq

/-- Every double already satisfies the infinite-place local conditions in H¹. -/
theorem double_mem_infinite_local {F : Type} [Field F] [NumberField F]
    (X : TopRep.{0} ℤ (Field.absoluteGaloisGroup F)) (x : continuousCohomology 1 X) :
    2 • x ∈ ContinuousCohomology.tateShafarevich (fun v : InfinitePlace F => v.Completion) X 1 := by
  apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
  intro v
  let G := Field.absoluteGaloisGroup v.Completion
  have dvd : Nat.card G ∣ 2 := arch_card v
  let : Finite G := Nat.finite_of_card_ne_zero (fun h => by simp [h] at dvd)
  let := Fintype.ofFinite G
  obtain ⟨k,hk⟩ := dvd
  rw [map_nsmul, hk, Nat.mul_comm, mul_smul,Nat.card_eq_fintype_card,card_kills_h1,smul_zero]

end DyadicDescent
#print axioms DyadicDescent.double_mem_infinite_local

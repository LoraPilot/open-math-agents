import CyclicCubicFiniteCertificate
import RationalDyadicCosets

/-! A finite Selmer count over the cubic field, allowing for its own rational points. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cyclic_cubic_finite_of_selmer_cosets (E : Affine ℚ) [E.IsElliptic]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (base : {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite) (n b : ℕ) :
    let D := E.baseChange L
    ∀ P : Fin b → D.galoisRepresentation,
      (∀ i g, D.galoisRepresentation.ρ g (P i) = P i) →
      (∀ i j, (∃ R : D.galoisRepresentation, (∀ g, D.galoisRepresentation.ρ g R = R) ∧
        (2^(n+1) : ℕ) • R = P i - P j) → i = j) →
      Nat.card (SelmerAt D (2^(n+1))) < b * (2^(n+1))^2 →
      {x : D.tateShafarevich | ∃ k : ℕ, (2^k : ℕ) • x = 0}.Finite := by
  intro D P fixed distinct small
  let : D.IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  let : Finite ((nsmulAddMonoidHom (α := selmerCocycles D) (2^(n+1))).ker) :=
    Set.finite_coe_iff.mpr (finite_selmer_level D (n+1))
  let : Finite (SelmerAt D (2^(n+1))) := Quotient.finite _
  apply cyclic_cubic_finite_certificate E L degree base n 0 (selmerAtToSha D (2^(n+1)))
  · exact fun x hx _ => (selmer_dyadic_image D (n+1) x).mpr hx
  · exact small.trans_le (Nat.mul_le_mul_right _ (dyadic_kernel_card_of_distinct_cosets D n b P fixed distinct))

end DyadicDescent
#print axioms DyadicDescent.cyclic_cubic_finite_of_selmer_cosets

import RestrictionImageIndex
import SelmerProjection
import RestrictionDescent
import FormalConjecturesForMathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Infinite

namespace DyadicDescent
/-- A finite extension identifies the closures compatibly with absolute restriction. -/
theorem absolute_restriction_equiv {K L : Type} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] :
    ∃ e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L,
      ∀ (g : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K),
        e ((Field.absoluteGaloisGroup.map (algebraMap K L) g).toAlgHom x) = g.toAlgHom (e x) := by
  obtain ⟨j,hj,hcomm⟩ := IsogenyFiber.restriction_embedding (algebraMap K L)
  let a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { j with commutes' := fun k => (hj k).trans (IsScalarTower.algebraMap_apply K L _ k).symm }
  have bij : Function.Bijective a := by
    refine ⟨a.injective, fun y => ?_⟩
    haveI : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
      Algebra.IsAlgebraic.trans K L _
    obtain ⟨p,hp,hy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) y
    let q := p.map (algebraMap K (AlgebraicClosure K))
    have hq : q.map j = p.map (algebraMap K (AlgebraicClosure L)) := by
      unfold q
      rw [Polynomial.map_map]
      exact congrArg (fun f => p.map f) (RingHom.ext a.commutes)
    have root : (q.map j).IsRoot y := by
      rw [hq,Polynomial.IsRoot,Polynomial.eval_map_algebraMap,hy]
    exact (IsAlgClosed.splits q).mem_range_of_isRoot (Polynomial.map_ne_zero hp) root
  let e := AlgEquiv.ofBijective a bij
  exact ⟨e,hcomm⟩

/-- For the registered absolute Galois restriction, the range has the degree
of the extension as its index, even for a nonnormal cubic field. -/
theorem absolute_restriction_index {K L : Type} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] :
    (Field.absoluteGaloisGroup.map (algebraMap K L)).toMonoidHom.range.index =
      Module.finrank K L := by
  obtain ⟨e,hcomm⟩ := absolute_restriction_equiv (K := K) (L := L)
  exact restriction_range_index e _ hcomm
end DyadicDescent
namespace DyadicDescent
open WeierstrassCurve

/-- Restriction along a homomorphism of odd-index image detects nonzero
dyadic classes, with the principal witness tested on the source group. -/
theorem nonprincipal_along_odd_image (E : Affine ℚ) (c : selmerCocycles E)
    {G : Type*} [Group G] (res : G →* Field.absoluteGaloisGroup ℚ)
    (odd : ¬ 2 ∣ res.range.index) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    (nz : cocycleProjection E c ≠ 0) :
    ¬ ∃ Q : E.galoisRepresentation, ∀ g : G,
      c.val (res g) = E.galoisRepresentation.ρ (res g) Q - Q := by
  rintro ⟨Q,hQ⟩
  letI : Finite (Field.absoluteGaloisGroup ℚ ⧸ res.range) :=
    Nat.finite_of_card_ne_zero (fun h => odd (by
      change res.range.index = 0 at h
      rw [h]
      exact dvd_zero 2))
  have kill := index_kills_principal_restriction E c res.range Q (by
    rintro _ ⟨g,rfl⟩
    exact hQ g)
  have divides := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr tors)
  rw [(Nat.prime_two.coprime_pow_of_not_dvd odd).gcd_eq_one] at divides
  exact nz (by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp divides)

end DyadicDescent
namespace DyadicDescent
open WeierstrassCurve

theorem nonprincipal_after_odd_restriction (E : Affine ℚ) (c : selmerCocycles E)
    (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
    (odd : ¬ 2 ∣ Module.finrank ℚ L) (n : ℕ)
    (tors : (2^n : ℕ) • cocycleProjection E c = 0)
    (nz : cocycleProjection E c ≠ 0) :
    ¬ ∃ Q : E.galoisRepresentation, ∀ g : Field.absoluteGaloisGroup L,
      let h := Field.absoluteGaloisGroup.map (algebraMap ℚ L) g
      c.val h = E.galoisRepresentation.ρ h Q - Q := by
  apply nonprincipal_along_odd_image E c
    (Field.absoluteGaloisGroup.map (algebraMap ℚ L)).toMonoidHom _ n tors nz
  rwa [absolute_restriction_index]

end DyadicDescent
#print axioms DyadicDescent.nonprincipal_after_odd_restriction

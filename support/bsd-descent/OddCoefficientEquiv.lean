import NativeIsogeny
import RestrictionDescent

namespace DyadicDescent
open WeierstrassCurve WeierstrassCurve.Affine IsogenyFiber
open scoped Classical

private theorem iterated_curve {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [Algebra F K] [CharZero K] :
    E.baseChange (AlgebraicClosure K) = (E.baseChange K).baseChange (AlgebraicClosure K) := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map] <;> exact IsScalarTower.algebraMap_apply F K _ _

/-- A compatible equivalence of algebraic closures gives an additive equivalence
on geometric points of the base-changed curve with the two Galois actions. -/
theorem restricted_geometric_points_equiv {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [Algebra F K] [CharZero K]
    (j : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K)
    (comm : ∀ (s : Field.absoluteGaloisGroup K) (x : AlgebraicClosure F),
      j ((Field.absoluteGaloisGroup.map (algebraMap F K) s).toAlgHom x) = s.toAlgHom (j x)) :
    ∃ e : E.galoisRepresentation ≃+ (E.baseChange K).galoisRepresentation, ∀ s P,
      e (E.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map (algebraMap F K) s) P) =
        (E.baseChange K).galoisRepresentation.ρ s (e P) := by
  let f := Point.map (W' := E) j.toAlgHom
  let b := Point.map (W' := E) j.symm.toAlgHom
  let e := AddEquiv.ofBijective f ⟨Point.map_injective _, fun Q => ⟨b Q, by
    cases Q with
    | zero => rfl
    | some x y h => simp [f,b,Point.map_some]⟩⟩
  refine ⟨e.trans (castPoints (iterated_curve E K)), fun s P => ?_⟩
  change castPoints (iterated_curve E K) (f (Point.map (W' := E) _ P)) =
    Point.map (W' := E.baseChange K) s.toAlgHom (castPoints (iterated_curve E K) (f P))
  cases P with
  | zero => change castPoints (iterated_curve E K) (0 : (E.baseChange (AlgebraicClosure K)).Point) = Point.map _ (castPoints (iterated_curve E K) 0); simp
  | some x y h =>
    simp only [f, Point.map_some, cast_some]
    exact (Point.some.injEq ..).mpr ⟨comm s x, comm s y⟩

end DyadicDescent
#print axioms DyadicDescent.restricted_geometric_points_equiv

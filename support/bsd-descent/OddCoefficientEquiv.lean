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
private theorem geometric_points_equiv_of_pair {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [Algebra F K] [CharZero K]
    (j : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K) :
    ∃ e : E.galoisRepresentation ≃+ (E.baseChange K).galoisRepresentation,
      ∀ (r : Field.absoluteGaloisGroup F) (s : Field.absoluteGaloisGroup K),
      (∀ x, j (r.toAlgHom x) = s.toAlgHom (j x)) → ∀ P,
      e (E.galoisRepresentation.ρ r P) = (E.baseChange K).galoisRepresentation.ρ s (e P) := by
  let f := Point.map (W' := E) j.toAlgHom
  let b := Point.map (W' := E) j.symm.toAlgHom
  let e := AddEquiv.ofBijective f ⟨Point.map_injective _, fun Q => ⟨b Q, by
    cases Q with
    | zero => rfl
    | some x y h => simp [f,b,Point.map_some]⟩⟩
  refine ⟨e.trans (castPoints (iterated_curve E K)), fun r s comm P => ?_⟩
  change castPoints (iterated_curve E K) (f (Point.map (W' := E) _ P)) =
    Point.map (W' := E.baseChange K) s.toAlgHom (castPoints (iterated_curve E K) (f P))
  cases P with
  | zero => change castPoints (iterated_curve E K) (0 : (E.baseChange (AlgebraicClosure K)).Point) = Point.map _ (castPoints (iterated_curve E K) 0); simp
  | some x y h =>
    simp only [f, Point.map_some, cast_some]
    exact (Point.some.injEq ..).mpr ⟨comm x, comm y⟩

/-- A compatible equivalence of algebraic closures gives an additive equivalence
on geometric points of the base-changed curve with the two Galois actions. -/
theorem restricted_geometric_points_equiv {F : Type} [Field F] [CharZero F] (E : Affine F) (K : Type) [Field K] [Algebra F K] [CharZero K]
    (j : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K)
    (comm : ∀ (s : Field.absoluteGaloisGroup K) (x : AlgebraicClosure F),
      j ((Field.absoluteGaloisGroup.map (algebraMap F K) s).toAlgHom x) = s.toAlgHom (j x)) :
    ∃ e : E.galoisRepresentation ≃+ (E.baseChange K).galoisRepresentation, ∀ s P,
      e (E.galoisRepresentation.ρ (Field.absoluteGaloisGroup.map (algebraMap F K) s) P) =
        (E.baseChange K).galoisRepresentation.ρ s (e P) := by
  obtain ⟨b,hb⟩ := geometric_points_equiv_of_pair E K j
  exact ⟨b,fun s => hb _ s (comm s)⟩

/-- The inverse geometric identification intertwines the transfer action of the
fixing subgroup, using the same closure equivalence as the coset witnesses. -/
theorem transfer_geometric_points_equiv {F : Type} [Field F] [CharZero F] (E : Affine F)
    (L : IntermediateField F (AlgebraicClosure F))
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L) :
    ∃ b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation,
      ∀ (h : L.fixingSubgroup) P,
        b ((E.baseChange L).galoisRepresentation.ρ ((L.fixingSubgroupEquiv.trans e.autCongr) h) P) =
          E.galoisRepresentation.ρ h.val (b P) := by
  obtain ⟨b,hb⟩ := geometric_points_equiv_of_pair E L (e.restrictScalars F)
  refine ⟨b.symm,fun h P => ?_⟩
  apply b.injective
  rw [b.apply_symm_apply,hb h.val ((L.fixingSubgroupEquiv.trans e.autCongr) h) (fun x => ?_),
    b.apply_symm_apply]
  change e (h.val.toAlgHom x) = e (h.val.toAlgHom (e.symm (e x)))
  rw [e.symm_apply_apply]

end DyadicDescent
#print axioms DyadicDescent.restricted_geometric_points_equiv
#print axioms DyadicDescent.transfer_geometric_points_equiv

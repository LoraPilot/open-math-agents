import TwistGeometricCoefficient

/-! A single identification of geometric points for subgroup restriction and closure conjugation. -/
namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber
open CategoryTheory TopRep ContRepresentation
open scoped Classical

theorem transfer_closure_conjugation_equiv {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L) :
    ∃ b : (E.baseChange L).galoisRepresentation ≃+ E.galoisRepresentation,
      (∀ (h : L.fixingSubgroup) P,
        b ((E.baseChange L).galoisRepresentation.ρ ((L.fixingSubgroupEquiv.trans e.autCongr) h) P) =
          E.galoisRepresentation.ρ h.val (b P)) ∧
      ∀ (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
        (j : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L),
        (∀ x, j (e x) = e (t x)) → ∀ P,
        b (closureConjugation E j P) = E.galoisRepresentation.ρ t (b P) := by
  let k := e.restrictScalars F
  let f := Point.map (W' := E) k.toAlgHom
  let g := Point.map (W' := E) k.symm.toAlgHom
  let a := AddEquiv.ofBijective f ⟨Point.map_injective _,fun Q => ⟨g Q,by
    cases Q with
    | zero => rfl
    | some x y h => simp [f,g,Point.map_some]⟩⟩
  have eq : E.baseChange (AlgebraicClosure L) = (E.baseChange L).baseChange (AlgebraicClosure L) := by
    ext <;> simp [WeierstrassCurve.baseChange,WeierstrassCurve.map] <;>
      exact IsScalarTower.algebraMap_apply F L _ _
  let c := castPoints eq
  let B : E.galoisRepresentation ≃+ (E.baseChange L).galoisRepresentation := a.trans c
  refine ⟨B.symm,?_,?_⟩
  · intro h P
    obtain ⟨Q,rfl⟩ := B.surjective P
    apply B.injective
    erw [B.apply_symm_apply,B.symm_apply_apply]
    change Point.map (W' := E.baseChange L) _ (c (f Q)) = c (f (Point.map (W' := E) _ Q))
    cases Q with
    | zero => simp [← Point.zero_def]
    | some x y hQ =>
      simp only [f,c,Point.map_some,cast_some]
      apply (Point.some.injEq ..).mpr
      exact ⟨congrArg (fun z => e (h.val z)) (e.symm_apply_apply x),
             congrArg (fun z => e (h.val z)) (e.symm_apply_apply y)⟩
  · intro t j comm P
    obtain ⟨Q,rfl⟩ := B.surjective P
    apply B.injective
    erw [B.apply_symm_apply,B.symm_apply_apply]
    change c (Point.map (W' := E) j.toAlgHom (c.symm (c (f Q)))) =
      c (f (Point.map (W' := E) t.toAlgHom Q))
    rw [c.symm_apply_apply]
    apply c.injective.eq_iff.mpr
    cases Q with
    | zero => rfl
    | some x y h => exact (Point.some.injEq ..).mpr ⟨comm x,comm y⟩

/-- The transfer coefficients for a specified closure lift act by geometric conjugation. -/
theorem geometric_transfer_coefficient {F : Type} [Field F] [NumberField F]
    (E : Affine F) (L : IntermediateField F (AlgebraicClosure F)) [NumberField L]
    [hn : L.fixingSubgroup.Normal] (e : AlgebraicClosure F ≃ₐ[L] AlgebraicClosure L)
    (t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (j : AlgebraicClosure L ≃ₐ[F] AlgebraicClosure L)
    (comm : ∀ x, j (e x) = e (t x)) (φ : Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup L) :
    let X := (E.baseChange L).galoisRepresentation
    let u := L.fixingSubgroupEquiv.trans e.autCongr
    (∀ h k : L.fixingSubgroup, k.val = t⁻¹*h.val*t → u k = φ (u h)) →
    ∃ (b : X ≃+ E.galoisRepresentation) (f : TopRep.res φ.toMonoidHom X ⟶ X),
      (∀ h P, b (X.ρ (u h) P) = E.galoisRepresentation.ρ h.val (b P)) ∧
      (∀ P : X, b (f.hom P) = E.galoisRepresentation.ρ t (b P)) ∧
      ∀ P : X, f.hom P = closureConjugation E j P := by
  intro X u conj
  obtain ⟨b,hb,action⟩ := transfer_closure_conjugation_equiv E L e
  let p : X →+ X := b.symm.toAddMonoidHom.comp
    ((E.galoisRepresentation.ρ t).toAddMonoidHom.comp b.toAddMonoidHom)
  have bp (P : X) : b (p P) = E.galoisRepresentation.ρ t (b P) := b.apply_symm_apply _
  have law (g : Field.absoluteGaloisGroup L) (P : X) : p (X.ρ (φ g) P) = X.ρ g (p P) := by
    obtain ⟨h,rfl⟩ := u.surjective g
    let k : L.fixingSubgroup := ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩
    apply b.injective
    rw [bp,←conj h k rfl]
    refine (congrArg (E.galoisRepresentation.ρ t) (hb k P)).trans ?_
    refine Eq.trans ?_ ((hb h (p P)).trans (congrArg (E.galoisRepresentation.ρ h.val) (bp P))).symm
    change (E.galoisRepresentation.ρ t * E.galoisRepresentation.ρ k.val) (b P) =
      (E.galoisRepresentation.ρ h.val * E.galoisRepresentation.ρ t) (b P)
    have eq : t*k.val = h.val*t := by simp [k,mul_assoc]
    exact congrArg (fun m : E.galoisRepresentation →L[ℤ] E.galoisRepresentation => m (b P)) ((map_mul E.galoisRepresentation.ρ t k.val).symm.trans
      ((congrArg E.galoisRepresentation.ρ eq).trans (map_mul E.galoisRepresentation.ρ h.val t)))
  let Y := res φ.toMonoidHom X
  have : DiscreteTopology Y := ⟨rfl⟩
  let cl : Y →L[ℤ] X := ⟨p.toIntLinearMap,continuous_of_discreteTopology⟩
  let f : Y ⟶ X := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup L))
    (show Y.ρ →ⁱL X.ρ from {
      toContinuousLinearMap := cl
      isIntertwining' := fun g => by
        ext P
        exact law g P })
  exact ⟨b,f,hb,bp,fun P => b.injective ((bp P).trans (action t j comm P).symm)⟩

end DyadicDescent
#print axioms DyadicDescent.transfer_closure_conjugation_equiv
#print axioms DyadicDescent.geometric_transfer_coefficient

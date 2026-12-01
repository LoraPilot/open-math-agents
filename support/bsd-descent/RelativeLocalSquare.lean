import LocalRestrictionSquare

namespace DyadicDescent
open CategoryTheory ContinuousCohomology WeierstrassCurve

/-- Two commuting paths of field embeddings induce conjugate absolute restrictions. -/
theorem relative_restriction_square {F K V W : Type} [Field F] [Field K] [Field V] [Field W]
    [CharZero F] [CharZero K] [CharZero V] [CharZero W]
    (p : F →+* K) (q : F →+* V) (k : K →+* W) (v : V →+* W)
    (square : k.comp p = v.comp q) :
    let S := (Field.absoluteGaloisGroup.map p).toMonoidHom.comp
      (Field.absoluteGaloisGroup.map k).toMonoidHom
    let T := (Field.absoluteGaloisGroup.map q).toMonoidHom.comp
      (Field.absoluteGaloisGroup.map v).toMonoidHom
    ∃ g : Field.absoluteGaloisGroup F, ∀ h, T h * g = g * S h := by
  intro S T
  let : Algebra F W := (k.comp p).toAlgebra
  let : Normal F (AlgebraicClosure F) := (show IsGalois F (AlgebraicClosure F) from IsGalois.mk).2
  obtain ⟨a,ea,ha⟩ := IsogenyFiber.restriction_embedding p
  obtain ⟨b,eb,hb⟩ := IsogenyFiber.restriction_embedding k
  obtain ⟨c,ec,hc⟩ := IsogenyFiber.restriction_embedding q
  obtain ⟨d,ed,hd⟩ := IsogenyFiber.restriction_embedding v
  let i : AlgebraicClosure F →ₐ[F] AlgebraicClosure W :=
    { b.comp a with commutes' := fun x => (congrArg b (ea x)).trans (eb _) }
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure W :=
    { d.comp c with commutes' := fun x => (congrArg d (ec x)).trans ((ed _).trans
        (congrArg (algebraMap W (AlgebraicClosure W)) (RingHom.congr_fun square x).symm)) }
  let u : Field.absoluteGaloisGroup W →* (AlgebraicClosure W ≃ₐ[F] AlgebraicClosure W) :=
    { toFun := fun h => h.restrictScalars F
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨g,_,e⟩ := conjugacy_of_compatible_embeddings i j S T u
    (fun h x => (congrArg b (ha _ x)).trans (hb h (a x)))
    (fun h x => (congrArg d (hc _ x)).trans (hd h (c x)))
  exact ⟨g,e⟩

theorem relative_square_local_zero {F K V W : Type} [Field F] [Field K] [Field V] [Field W]
    [CharZero F] [CharZero K] [CharZero V] [CharZero W] (E : Affine F)
    (z : cocycles E.galoisRepresentation 1)
    (p : F →+* K) (q : F →+* V) (k : K →+* W) (v : V →+* W)
    (square : k.comp p = v.comp q)
    (hz : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map q) (𝟙 _) 1).hom (π _ 1 z) = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map k) (𝟙 _) 1).hom
      ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map p) (𝟙 _) 1).hom (π _ 1 z)) = 0 := by
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero _ z hz
  obtain ⟨g,comm⟩ := relative_restriction_square q p v k square.symm
  apply DescentPrincipal.iterated_restriction_zero _ _ _ z
    (E.galoisRepresentation.ρ g Q - DescentPrincipal.inhom _ z g)
  intro h
  exact DescentPrincipal.principal_on_conjugate z _ _ g comm Q
    (fun s => hQ (Field.absoluteGaloisGroup.map v s)) h

end DyadicDescent
#print axioms DyadicDescent.relative_square_local_zero

import FiniteNormedShaWitness

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve

/-- A Sha cocycle is principal for the actual stabilizer action when its
restriction acts through the chosen embedding into the local algebraic closure. -/
theorem finite_stabilizer_sha_witness {V L K : Type} [Field V] [CharZero V]
    [Field L] [NumberField L] (W : IntermediateField V (AlgebraicClosure V))
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (m : K ≃+* W) (j : L →+* K)
    (small : ∃ a : L, a ≠ 0 ∧ ‖j a‖ < 1)
    (i : AlgebraicClosure L →+* AlgebraicClosure V)
    (base : ∀ x : L, i (algebraMap L _ x) = (m (j x) : AlgebraicClosure V))
    (s : W.fixingSubgroup →* Field.absoluteGaloisGroup L)
    (comm : ∀ (h : W.fixingSubgroup) x, i ((s h).toAlgHom x) = h.val.toAlgHom (i x))
    (E : Affine L) (z : cocycles E.galoisRepresentation 1)
    (hz : π _ 1 z ∈ E.tateShafarevich) :
    ∃ P : E.galoisRepresentation, ∀ h : W.fixingSubgroup,
      DescentPrincipal.inhom _ z (s h) = E.galoisRepresentation.ρ (s h) P - P := by
  obtain ⟨Q,hQ⟩ := finite_normed_sha_witness j small E z hz
  let : Algebra L K := j.toAlgebra
  let : Algebra L (AlgebraicClosure V) := (W.val.toRingHom.comp (m.toRingHom.comp j)).toAlgebra
  let : Normal L (AlgebraicClosure L) := (show IsGalois L (AlgebraicClosure L) from IsGalois.mk).2
  let : IsAlgClosure W (AlgebraicClosure V) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := V) W⟩
  let e := IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure V) m
  have em (x : K) : e (algebraMap K _ x) = (m x : AlgebraicClosure V) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _
  let d : W.fixingSubgroup →* Field.absoluteGaloisGroup K :=
    { toFun := fun h => AlgEquiv.ofRingEquiv (f := (e.trans h.val.toRingEquiv).trans e.symm)
        (fun x => e.injective (by
          change e (e.symm (h.val.toAlgHom (e (algebraMap K _ x)))) = _
          rw [e.apply_symm_apply,em]
          exact (IntermediateField.mem_fixingSubgroup_iff W _).mp h.prop _ (m x).prop))
      map_one' := by apply AlgEquiv.ext; intro x; exact e.symm_apply_apply _
      map_mul' := fun g h => by apply AlgEquiv.ext; intro x; change _ = e.symm (g.val.toAlgHom (e (e.symm _))); rw [e.apply_symm_apply]; rfl }
  obtain ⟨b,eb,hb⟩ := IsogenyFiber.restriction_embedding j
  let a : AlgebraicClosure L →ₐ[L] AlgebraicClosure V :=
    { e.toRingHom.comp b with commutes' := fun x => (congrArg e (eb x)).trans (em _) }
  let k : AlgebraicClosure L →ₐ[L] AlgebraicClosure V := { i with commutes' := base }
  let u : W.fixingSubgroup →* (AlgebraicClosure V ≃ₐ[L] AlgebraicClosure V) :=
    { toFun := fun h => AlgEquiv.ofRingEquiv (f := h.val.toRingEquiv)
        (fun x => (IntermediateField.mem_fixingSubgroup_iff W _).mp h.prop _ (m (j x)).prop)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let t := (Field.absoluteGaloisGroup.map j).toMonoidHom.comp d
  obtain ⟨g,_,hg⟩ := conjugacy_of_compatible_embeddings a k t s u (fun h x => by
    change e (b (((Field.absoluteGaloisGroup.map j) (d h)).toAlgHom x)) = _
    rw [hb]
    exact e.apply_symm_apply _) comm
  exact ⟨E.galoisRepresentation.ρ g Q - DescentPrincipal.inhom _ z g,
    DescentPrincipal.principal_on_conjugate z t s g hg Q (fun h => hQ (d h))⟩

end DyadicDescent
#print axioms DyadicDescent.finite_stabilizer_sha_witness

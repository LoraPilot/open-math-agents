import IsogenyKernel
import ShaMorphism

namespace IsogenyFiber

open scoped Classical
open CategoryTheory TopRep ContRepresentation ContinuousCohomology WeierstrassCurve.Affine

private abbrev G := Field.absoluteGaloisGroup ℚ

/-- Doubling is constant on each fiber of the geometric two-isogeny. -/
private theorem double_fiber (a : ℚ) (ha : a ≠ 0) {P Q}
    (h : geometricHom a ha P = geometricHom a ha Q) : P + P = Q + Q := by
  have hz : geometricHom a ha (P-Q) = 0 := by simp [h]
  have T : ((curve a).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0 := by
    have e : (curve a).baseChange (AlgebraicClosure ℚ) = curve (a : AlgebraicClosure ℚ) := by
      ext <;> simp [curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [e]; exact smooth _ (by exact_mod_cast ha) ((on_curve _ _ _).mpr (by ring))
  have hd : (P-Q)+(P-Q) = 0 := by
    rcases (geometric_kernel a ha T _).mp hz with h0 | hT
    · simp [h0]
    · rw [hT]; apply Point.add_self_of_Y_eq
      simp [WeierstrassCurve.Affine.negY,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  abel_nf at hd ⊢
  exact sub_eq_zero.mp (by convert hd using 1; abel)

/-- The normalized dual sends a point to twice any geometric lift. -/
noncomputable def normalizedDual (a : ℚ) (ha : a ≠ 0) :
    ((curve (-4*a)).baseChange (AlgebraicClosure ℚ)).Point →+
      ((curve a).baseChange (AlgebraicClosure ℚ)).Point := by
  let lift := Function.surjInv (geometric_surjective a ha)
  have spec := Function.rightInverse_surjInv (geometric_surjective a ha)
  exact { toFun := fun Q => lift Q + lift Q
          map_zero' := (double_fiber a ha (P := lift 0) (Q := 0) (by rw [spec,map_zero])).trans (zero_add _)
          map_add' := fun P Q => (double_fiber a ha (P := lift (P+Q)) (Q := lift P + lift Q)
            (by rw [spec,map_add,spec,spec])).trans (by abel) }

theorem normalizedDual_comp (a : ℚ) (ha : a ≠ 0) (P) :
    normalizedDual a ha (geometricHom a ha P) = P + P :=
  double_fiber a ha (Function.rightInverse_surjInv (geometric_surjective a ha) _)

noncomputable def dualMorphism (a : ℚ) (ha : a ≠ 0) :
    (curve (-4*a)).galoisRepresentation ⟶ (curve a).galoisRepresentation := by
  let X := (curve (-4*a)).galoisRepresentation
  have : DiscreteTopology X := ⟨rfl⟩
  let cl : X →L[ℤ] (curve a).galoisRepresentation :=
    ⟨(normalizedDual a ha).toIntLinearMap,continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ G) (show X.ρ →ⁱL _ from
    { toContinuousLinearMap := cl, isIntertwining' := ?_ })
  intro g; ext Q
  obtain ⟨P,rfl⟩ := geometric_surjective a ha Q
  change normalizedDual a ha (Point.map (W' := curve (-4*a)) g.toAlgHom _) =
    Point.map (W' := curve a) g.toAlgHom (normalizedDual a ha _)
  rw [← geometric_equivariant,normalizedDual_comp,normalizedDual_comp,map_add]

theorem doubling_on_sha {K : Type} [Field K] [NumberField K] {U V : WeierstrassCurve.Affine K}
    (f : U.galoisRepresentation ⟶ V.galoisRepresentation)
    (g : V.galoisRepresentation ⟶ U.galoisRepresentation)
    (double : ∀ P, g.hom (f.hom P) = P + P) (S : U.tateShafarevich) :
    shaMorphism g (shaMorphism f S) = 2 • S := by
  let X := U.galoisRepresentation
  let Y := V.galoisRepresentation
  let i := ContinuousMonoidHom.id (Field.absoluteGaloisGroup K)
  obtain ⟨z,hz⟩ := DescentPrincipal.π_one_surjective X S.val
  let w := cocyclesMap i f 1 z
  have hc : cocyclesMap i g 1 w = z + z := by
    apply DescentPrincipal.iCycles_injective
    rw [map_add]
    have hf := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap i f) 1) z
    have hg := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap i g) 1) w
    rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at hf hg
    change (homogeneousCochains Y).iCycles 1 w = _ at hf
    rw [hg]
    apply Subtype.ext
    ext u v
    change g.hom (((homogeneousCochains Y).iCycles 1 w).1 u v) = _
    rw [hf]
    exact double _
  apply Subtype.ext
  change (ContinuousCohomology.map i g 1).hom ((ContinuousCohomology.map i f 1).hom S.val) = 2 • S.val
  rw [← hz,two_nsmul]
  have hf := ConcreteCategory.congr_hom (π_map i f 1) z
  have hg := ConcreteCategory.congr_hom (π_map i g 1) w
  change (ContinuousCohomology.map i f 1).hom (π X 1 z) = π Y 1 w at hf
  change (ContinuousCohomology.map i g 1).hom (π Y 1 w) = π X 1 _ at hg
  rw [hf,hg]
  exact (congrArg (π X 1).hom hc).trans (map_add (π X 1).hom z z)

/-- The dual after the original isogeny acts as doubling on the registered Sha group. -/
theorem dual_comp_on_sha (a : ℚ) (ha : a ≠ 0) (S : (curve a).tateShafarevich) :
    shaMorphism (dualMorphism a ha) (shaMorphism (isogenyMorphism a ha) S) = 2 • S :=
  doubling_on_sha (isogenyMorphism a ha) (dualMorphism a ha) (fun P => normalizedDual_comp a ha P) S

theorem isogeny_comp_dual_on_sha (a : ℚ) (ha : a ≠ 0) (S : (curve (-4*a)).tateShafarevich) :
    shaMorphism (isogenyMorphism a ha) (shaMorphism (dualMorphism a ha) S) = 2 • S := by
  apply doubling_on_sha
  intro Q
  obtain ⟨P,rfl⟩ := geometric_surjective a ha Q
  change geometricHom a ha (normalizedDual a ha (geometricHom a ha P)) = _
  rw [normalizedDual_comp,map_add] <;> rfl

end IsogenyFiber
#print axioms IsogenyFiber.dual_comp_on_sha
#print axioms IsogenyFiber.isogeny_comp_dual_on_sha

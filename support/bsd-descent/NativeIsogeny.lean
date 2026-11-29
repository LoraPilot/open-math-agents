import IsogenyAdditive
import KernelLift

namespace IsogenyFiber
open WeierstrassCurve.Affine ContinuousCohomology
open scoped Classical

private abbrev C := AlgebraicClosure ℚ

private noncomputable def castPoints {K : Type*} [Field K] {U V : WeierstrassCurve.Affine K}
    (e : U=V) : U.Point ≃+ V.Point := by subst V; exact AddEquiv.refl _

private theorem cast_some {K : Type*} [Field K] {U V : WeierstrassCurve.Affine K} (e : U=V)
    (x y : K) (h : U.Nonsingular x y) :
    castPoints e (.some x y h) = .some x y (e ▸ h) := by subst V; rfl

private theorem srcCurve (a : ℚ) : (curve a).baseChange C = curve (a : C) := by
  ext <;> simp [curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]

private theorem dstCurve (a : ℚ) : (curve (-4*a)).baseChange C = curve (-4*(a : C)) := by
  rw [srcCurve]; push_cast; rfl

noncomputable def geometricHom (a : ℚ) (ha : a ≠ 0) :
    ((curve a).baseChange C).Point →+ ((curve (-4*a)).baseChange C).Point :=
  (castPoints (dstCurve a).symm).toAddMonoidHom.comp
    ((twoIsogenyHom (a : C) (by exact_mod_cast ha)).comp (castPoints (srcCurve a)).toAddMonoidHom)

private theorem geometric_some (a : ℚ) (ha : a ≠ 0) (x y : C)
    (h : ((curve a).baseChange C).Nonsingular x y) (hx : x ≠ 0) :
    ∃ h', geometricHom a ha (.some x y h) =
      .some (imageX (a : C) x) (imageY (a : C) x y) h' := by
  simp only [geometricHom,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,cast_some]
  change ∃ h', castPoints (dstCurve a).symm (twoIsogeny (a : C) (by exact_mod_cast ha) (.some x y (srcCurve a ▸ h))) = .some _ _ h'
  simp only [twoIsogeny,dif_neg hx,cast_some]
  exact ⟨(dstCurve a).symm ▸ smooth _ (mul_ne_zero (by norm_num) (by exact_mod_cast ha)) (maps_to_dual (a : C) x y hx (srcCurve a ▸ h.1)), trivial⟩

theorem geometric_kernel (a : ℚ) (ha : a ≠ 0)
    (T : ((curve a).baseChange C).Nonsingular 0 0) (P : ((curve a).baseChange C).Point) :
    geometricHom a ha P = 0 ↔ P=0 ∨ P=.some 0 0 T := by
  have eq : castPoints (srcCurve a) (.some 0 0 T)=kernelPoint (a : C) (by exact_mod_cast ha) :=
    cast_some _ _ _ _
  change castPoints (dstCurve a).symm (twoIsogeny (a : C) (by exact_mod_cast ha) (castPoints (srcCurve a) P)) = 0 ↔ _
  rw [map_eq_zero_iff _ (castPoints _).injective,twoIsogeny_kernel,←eq]
  simp

theorem geometric_surjective (a : ℚ) (ha : a ≠ 0) : Function.Surjective (geometricHom a ha) :=
  (castPoints (dstCurve a).symm).surjective.comp
    ((twoIsogeny_surjective (a : C) (by exact_mod_cast ha)).comp (castPoints (srcCurve a)).surjective)

theorem geometric_equivariant (a : ℚ) (ha : a ≠ 0) (g : Field.absoluteGaloisGroup ℚ)
    (P : ((curve a).baseChange C).Point) :
    geometricHom a ha (Point.map (W' := curve a) g.toAlgHom P) =
      Point.map (W' := curve (-4*a)) g.toAlgHom (geometricHom a ha P) := by
  cases P with
  | zero => change geometricHom a ha 0 = Point.map (W' := curve (-4*a)) g.toAlgHom (geometricHom a ha 0); rw [map_zero,Point.map_zero]
  | some x y h =>
    by_cases hx : x=0
    · subst x
      have E : (curve (a : C)).Equation 0 y := srcCurve a ▸ h.1
      have hy : y=0 := by simpa using (on_curve _ _ _).mp E
      subst y
      have zero := (geometric_kernel a ha h _).mpr (Or.inr rfl)
      rw [zero,map_zero,Point.map_some]
      apply (geometric_kernel a ha h _).mpr
      right; congr 1 <;> simp
    · obtain ⟨_,h1⟩ := geometric_some a ha x y h hx
      rw [h1,Point.map_some,Point.map_some]
      obtain ⟨_,h2⟩ := geometric_some a ha _ _ _ ((map_ne_zero g.toAlgHom).mpr hx)
      rw [h2,Point.some.injEq]
      simp [imageX,imageY]

end IsogenyFiber
#print axioms IsogenyFiber.geometric_equivariant

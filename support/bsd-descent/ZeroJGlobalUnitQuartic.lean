import ZeroJTwoAdic

/-! Local-to-global solubility for rational unit labels in the four tested
global squareclasses of the zero-j twist family. -/
namespace DyadicDescent

theorem zero_j_unit_quartic_global (s t u : ℚ) (ns : s ≠ 0) (nt : t ≠ 0)
    (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 15) :
    let C := 6*s^2
    LocallySolubleQuartic ℚ_[2] (-6*C) (-3*C^2) (u*t^2) →
    LocallySolubleQuartic ℚ (-6*C) (-3*C^2) (u*t^2) := by
  intro C localPoint
  let j := algebraMap ℚ ℚ_[2]
  have choices : j u = 1 ∨ j u = 3 ∨ j u = 5 ∨ j u = 15 := by
    rcases hu with h | h | h | h <;> simp [h,j]
  have good := (zero_j_two_adic_dual_unit_test (j s) (j t) ((map_ne_zero j).mpr ns)
    ((map_ne_zero j).mpr nt) (j u) choices).mp
  have point : LocallySolubleQuartic ℚ_[2] (-6*(6*j s^2)) (-3*(6*j s^2)^2) (j u*j t^2) := by
    simpa only [LocallySolubleQuartic,C,j,Algebra.algebraMap_self,RingHom.id_apply,
      map_mul,map_pow,map_neg,map_ofNat] using localPoint
  rcases good point with h | h
  · have one : u = 1 := j.injective (h.trans (map_one j).symm)
    subst u
    exact ⟨1,0,t,Or.inl one_ne_zero,by simp; ring⟩
  · have three : u = 3 := j.injective (h.trans (map_ofNat j 3).symm)
    subst u
    refine ⟨0,1,4*C/t,Or.inr one_ne_zero,?_⟩
    simp only [Algebra.algebraMap_self,RingHom.id_apply]
    field_simp
    ring

open WeierstrassCurve.Affine ContinuousCohomology
open scoped Classical

theorem zero_j_unit_class_vanishes (s t u : ℚ) (ns : s ≠ 0) (nt : t ≠ 0)
    (hu : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 15) :
    let C := 6*s^2
    let a := -6*C
    let b := -3*C^2
    let r := u*t^2
    ∀ (T : AlgebraicClosure ℚ) (_ : T ≠ 0) (_ : T^2 = algebraMap ℚ _ r)
      (z : cocycles (descentModel a b).galoisRepresentation 1)
      (hT : ((descentModel a b).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0),
      (∀ g : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z g =
        if g.toAlgHom T = T then 0 else Point.some 0 0 hT) →
      LocallySolubleQuartic ℚ_[2] a b r → π _ 1 z = 0 := by
  intro C a b r T nT root z hT values localPoint
  have nC : C ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ns)
  have nb : b ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nC)
  have nd : a^2-4*b ≠ 0 := by
    rw [show a^2-4*b = 48*C^2 by dsimp [a,b]; ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ nC)
  exact (quadratic_class_zero_iff_quartic a b r nb nd T nT root z hT values).mpr
    (zero_j_unit_quartic_global s t u ns nt hu localPoint)

end DyadicDescent
#print axioms DyadicDescent.zero_j_unit_quartic_global
#print axioms DyadicDescent.zero_j_unit_class_vanishes

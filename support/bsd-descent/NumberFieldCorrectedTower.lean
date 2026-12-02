import NumberFieldTowerDetection
import FiniteSelmerCocycles

/-! A finite set depending only on the curve detects every Sha tower
after every global Kummer correction, over any number field. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical

theorem finite_corrected_tower_test_with_torsion {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] :
    ∃ W : Finset (Field.absoluteGaloisGroup K),
      (∀ g ∈ W, ∀ T : E.galoisRepresentation, (2 : ℕ) • T = 0 → E.galoisRepresentation.ρ g T = T) ∧
      ∀ s : ℕ → E.tateShafarevich, s 0 ≠ 0 → 2 • s 0 = 0 → (∀ i, 2 • s (i+1) = s i) →
      ∃ z : ℕ → cocycles E.galoisRepresentation 1, (∀ n, π _ 1 (z n) = (s n).val) ∧
      (∀ n g, (2^(n+1) : ℕ) • DescentPrincipal.inhom _ (z n) g = 0) ∧
      (∀ n g, 2 • DescentPrincipal.inhom _ (z (n+1)) g = DescentPrincipal.inhom _ (z n) g) ∧
      ∀ n (Q : E.galoisRepresentation),
        (∀ g, E.galoisRepresentation.ρ g ((2^(n+1) : ℕ) • Q) = (2^(n+1) : ℕ) • Q) →
        ∃ g ∈ W, (2^n : ℕ) • (DescentPrincipal.inhom _ (z n) g -
          (E.galoisRepresentation.ρ g Q-Q)) ≠ 0 := by
  classical
  let X := E.galoisRepresentation
  let D := {c : selmerCocycles E // (2 : ℕ) • c = 0}
  have : Finite D := Set.finite_coe_iff.mpr (finite_selmer_level E 1)
  let Fix (g : Field.absoluteGaloisGroup K) := ∀ T : X, (2 : ℕ) • T = 0 → X.ρ g T = T
  let B := {d : D // ∃ g, Fix g ∧ d.val.val g ≠ 0}
  let := Fintype.ofFinite B
  let f (b : B) := b.property.choose
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro g hg
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hg
    exact b.property.choose_spec.1
  intro s nz two half
  obtain ⟨z,rep,step,tors⟩ := compatible_representatives E (geometric_half E) s two half
  refine ⟨z,rep,tors,step,?_⟩
  intro n Q hQ
  let V := (2^n : ℕ) • Q
  have dbl : 2 • V = (2^(n+1) : ℕ) • Q := by
    change 2 • ((2^n : ℕ) • Q) = _
    rw [←mul_smul,←pow_succ']
  obtain ⟨w,cl,val⟩ := IsogenyFiber.subtract_principal E (z 0) V
  have wt (g) : (2 : ℕ) • DescentPrincipal.inhom _ w g = 0 := by
    rw [val,nsmul_sub,nsmul_sub,←map_nsmul,dbl,hQ,sub_self,sub_zero]
    exact tors 0 g
  let d : selmerCocycles E := ⟨DescentPrincipal.inhom _ w,
    (mem_selmerCocycles E _).mpr ⟨w,(cl.trans (rep 0)).symm ▸ (s 0).property,rfl⟩⟩
  let t : D := ⟨d,Subtype.ext (funext wt)⟩
  have ex : ∃ g, Fix g ∧ t.val.val g ≠ 0 := by
    by_contra! h
    obtain ⟨P,_,hp⟩ := two_division_field_detects E _ wt (DescentPrincipal.inhom_mul w) h
    exact nz (Subtype.ext ((cl.trans (rep 0)).symm.trans (DescentPrincipal.π_eq_zero_of_inhom _ P hp)))
  let b : B := ⟨t,ex⟩
  let g := f b
  have down (j : ℕ) : (2^j : ℕ) • DescentPrincipal.inhom _ (z j) g =
      DescentPrincipal.inhom _ (z 0) g := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,mul_smul,step,ih]
  refine ⟨g,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩,?_⟩
  have ne : DescentPrincipal.inhom _ w g ≠ 0 := b.property.choose_spec.2
  rw [nsmul_sub,down,nsmul_sub,←map_nsmul]
  exact (val g) ▸ ne

theorem finite_corrected_tower_test {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] :
    ∃ W : Finset (Field.absoluteGaloisGroup K),
      (∀ g ∈ W, ∀ T : E.galoisRepresentation, (2 : ℕ) • T = 0 → E.galoisRepresentation.ρ g T = T) ∧
      ∀ s : ℕ → E.tateShafarevich, s 0 ≠ 0 → 2 • s 0 = 0 → (∀ i, 2 • s (i+1) = s i) →
      ∃ z : ℕ → cocycles E.galoisRepresentation 1, (∀ n, π _ 1 (z n) = (s n).val) ∧
      (∀ n g, 2 • DescentPrincipal.inhom _ (z (n+1)) g = DescentPrincipal.inhom _ (z n) g) ∧
      ∀ n (Q : E.galoisRepresentation),
        (∀ g, E.galoisRepresentation.ρ g ((2^(n+1) : ℕ) • Q) = (2^(n+1) : ℕ) • Q) →
        ∃ g ∈ W, (2^n : ℕ) • (DescentPrincipal.inhom _ (z n) g -
          (E.galoisRepresentation.ρ g Q-Q)) ≠ 0 := by
  obtain ⟨W,fix,test⟩ := finite_corrected_tower_test_with_torsion E
  refine ⟨W,fix,?_⟩
  intro s nz two half
  obtain ⟨z,rep,_,step,detect⟩ := test s nz two half
  exact ⟨z,rep,step,detect⟩

end DyadicDescent
#print axioms DyadicDescent.finite_corrected_tower_test

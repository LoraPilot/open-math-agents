import TwoDivisionField
import TowerKummer
import TowerSplitting

/-! A Sha tower over a number field is visible at all depths at one
automorphism fixing the geometric two-torsion. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical

theorem numberField_tower_detection {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] (s : ℕ → E.tateShafarevich)
    (nz : s 0 ≠ 0) (two : 2 • s 0 = 0) (half : ∀ i, 2 • s (i+1) = s i) :
    ∃ (z : ℕ → cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K),
      (∀ i, π _ 1 (z i) = (s i).val) ∧
      (∀ P : E.galoisRepresentation, (2 : ℕ) • P = 0 → E.galoisRepresentation.ρ σ P = P) ∧
      (∀ i g, 2 • DescentPrincipal.inhom _ (z (i+1)) g = DescentPrincipal.inhom _ (z i) g) ∧
      ∀ i, addOrderOf (DescentPrincipal.inhom _ (z i) σ) = 2^(i+1) := by
  obtain ⟨z,rep,step,tors⟩ := compatible_representatives E (geometric_half E) s two half
  let c := DescentPrincipal.inhom _ (z 0)
  have ex : ∃ σ : Field.absoluteGaloisGroup K,
      (∀ P : E.galoisRepresentation, (2 : ℕ) • P = 0 → E.galoisRepresentation.ρ σ P = P) ∧
      c σ ≠ 0 := by
    by_contra! h
    obtain ⟨P,_,hp⟩ := two_division_field_detects E c (tors 0) (DescentPrincipal.inhom_mul _) h
    exact nz (Subtype.ext ((rep 0).symm.trans (DescentPrincipal.π_eq_zero_of_inhom _ P hp)))
  obtain ⟨σ,fixed,ne⟩ := ex
  exact ⟨z,σ,rep,fixed,step,TowerSplitting.level_order _ ne (tors 0 σ) (fun i => step i σ)⟩

end DyadicDescent
#print axioms DyadicDescent.numberField_tower_detection

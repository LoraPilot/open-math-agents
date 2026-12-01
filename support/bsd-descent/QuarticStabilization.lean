import DivisionModelTower
import QuarticShaMembership
import UniversalTwoTest

/-! A finite-depth obstruction for persistent quartics on division-field models
suffices for the registered rational stabilization statement. -/

namespace DyadicDescent
open WeierstrassCurve

theorem universal_h2_of_no_persistent_quartic
    (exclude : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) →
      ∀ (a b : L), b ≠ 0 → a^2-4*b ≠ 0 →
      ∀ T : ℕ → (descentModel a b).tateShafarevich, (∀ n, 2 • T (n+1) = T n) →
        ¬ PersistentQuartic a b T) :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  apply OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.main OMA.solution
  intro E hE
  rintro ⟨S,nz,two,half⟩
  obtain ⟨L,hL,deg,C,a,b,_,hb,hd,T,step,bot,nt⟩ :=
    division_model_tower E S half 1 (by simpa using two) nz
  rcases persistent_quartic_of_tower a b hb hd T nt (by simpa using bot) step with h|h
  · exact exclude L deg a b hb hd T step h
  · have disc : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
      rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
      exact mul_ne_zero (by norm_num) hb
    exact exclude L deg _ _ hd disc (fun n => descentShaHom a b hb hd (T n)) (fun n => (map_nsmul (descentShaHom a b hb hd) 2 (T (n+1))).symm.trans
      (congrArg (descentShaHom a b hb hd) (step n))) h

end DyadicDescent
#print axioms DyadicDescent.universal_h2_of_no_persistent_quartic

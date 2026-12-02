import ConductorSevenForwardTower
import ConductorSevenDualTower
import NumberFieldVariableChange

/-! No infinite doubling tower on the conductor-seven cubic descent model. -/
namespace DyadicDescent
open NumberField

theorem seven_cubic_no_tower {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : Module.finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2) :
    let a := 3*(T:L)+1
    let b := 3*(T:L)^2+2*(T:L)-2
    ¬ ∃ S : ℕ → (descentModel a b).tateShafarevich, S 0 ≠ 0 ∧ 2 • S 0 = 0 ∧
      ∀ n, 2 • S (n+1) = S n := by
  intro a b
  rintro ⟨S,ns,two,half⟩
  have hb : b ≠ 0 := by
    have eq : (-3+(T:L)+2*(T:L)^2)*b = 7 := by dsimp [b]; linear_combination (6*(T:L)+1)*root
    intro z; rw [z,mul_zero] at eq; norm_num at eq
  have hd : a^2-4*b ≠ 0 := by
    have eq : (1+(T:L)+(T:L)^2)*(a^2-4*b) = 7 := by dsimp [a,b]; linear_combination (-3*(T:L)-2)*root
    intro z; rw [z,mul_zero] at eq; norm_num at eq
  exact (persistent_quartic_of_tower a b hb hd S ns two half).elim
    (seven_no_persistent_forward B degree T root gen S)
    (seven_no_persistent_dual B degree T root gen _)

open WeierstrassCurve in
theorem seven_original_cubic_no_tower {L : Type} [Field L] [NumberField L] (B : PowerBasis ℚ L)
    (degree : Module.finrank ℚ L = 3) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2) :
    let E : Affine L := ⟨0,1,0,-2,-1⟩
    ¬ ∃ S : ℕ → E.tateShafarevich, S 0 ≠ 0 ∧ 2 • S 0 = 0 ∧
      ∀ n, 2 • S (n+1) = S n := by
  intro E
  rintro ⟨S,ns,two,half⟩
  letI : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by norm_num [E,Δ,b₂,b₄,b₆,b₈])⟩
  let C : VariableChange L := ⟨1,(T:L),0,0⟩
  obtain ⟨f,hf⟩ := BSDRootTransport.sha_embedding_of_variable_change E C
  have eq : C • E = descentModel (3*(T:L)+1) (3*(T:L)^2+2*(T:L)-2) :=
    seven_cubic_root_model (T:L) root
  apply seven_cubic_no_tower B degree T root gen
  rw [←eq]
  exact ⟨fun n => f (S n),fun h => ns (hf (h.trans (map_zero f).symm)),
    (map_nsmul f _ _).symm.trans ((congrArg f two).trans (map_zero f)),
    fun n => (map_nsmul f _ _).symm.trans (congrArg f (half n))⟩

end DyadicDescent
#print axioms DyadicDescent.seven_cubic_no_tower
#print axioms DyadicDescent.seven_original_cubic_no_tower

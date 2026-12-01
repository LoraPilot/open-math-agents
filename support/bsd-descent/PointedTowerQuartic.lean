import PointedModelTower
import QuarticShaMembership

/-! A tower in the registered odd-field child produces a persistent quartic over the given field. -/
namespace DyadicDescent
open WeierstrassCurve

theorem pointed_tower_quartic {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (E : Affine K) [E.IsElliptic] (P : E.Point) (np : P ≠ 0) (tp : 2 • P = 0)
    (S : ℕ → E.tateShafarevich) (nz : S 0 ≠ 0) (bot : 2 • S 0 = 0)
    (half : ∀ n, 2 • S (n+1) = S n) :
    ∃ (C : VariableChange K) (a b : K), C • E = descentModel a b ∧
      ∃ (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (T : ℕ → (descentModel a b).tateShafarevich),
        T 0 ≠ 0 ∧ 2 • T 0 = 0 ∧ (∀ n, 2 • T (n+1) = T n) ∧
        (PersistentQuartic a b T ∨ PersistentQuartic (-2*a) (a^2-4*b)
          (fun n => descentShaHom a b hb hd (T n))) := by
  obtain ⟨C,a,b,model,hb,hd,T,nt,two,step⟩ := pointed_model_tower E P np tp S nz bot half
  exact ⟨C,a,b,model,hb,hd,T,nt,two,step,persistent_quartic_of_tower a b hb hd T nt two step⟩

end DyadicDescent
#print axioms DyadicDescent.pointed_tower_quartic

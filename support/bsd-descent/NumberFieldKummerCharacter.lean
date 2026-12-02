import NumberFieldCorrectedTower
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod

/-! A binary character of finitely many two-torsion evaluations separates
a tower bottom from all rational-point Kummer corrections simultaneously. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
open scoped Classical

private theorem separating_character {A : Type*} [AddCommGroup A]
    (two : ∀ a : A, (2 : ℕ) • a = 0) (H : AddSubgroup A) (a : A) (outside : a ∉ H) :
    ∃ χ : A →+ ZMod 2, H ≤ χ.ker ∧ χ a = 1 := by
  let := QuotientAddGroup.zmodModule (H := H) (fun x => (two x).symm ▸ H.zero_mem)
  have ne : QuotientAddGroup.mk' H a ≠ 0 := fun h => outside ((QuotientAddGroup.eq_zero_iff _).mp h)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) ne
  exact ⟨f.toAddMonoidHom.comp (QuotientAddGroup.mk' H),
    fun x hx => by change f (x : A ⧸ H) = 0; rw [(QuotientAddGroup.eq_zero_iff x).mpr hx,map_zero],hf⟩

theorem finite_kummer_character {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] :
    let X := E.galoisRepresentation
    let T := (nsmulAddMonoidHom (α := X) 2).ker
    ∃ W : Finset (Field.absoluteGaloisGroup K),
      ∀ s : ℕ → E.tateShafarevich, s 0 ≠ 0 → 2 • s 0 = 0 → (∀ i, 2 • s (i+1) = s i) →
      ∃ (z : ℕ → cocycles X 1) (χ : (W → T) →+ ZMod 2),
        (∀ n, π _ 1 (z n) = (s n).val) ∧
        (∀ n, ∃ v : W → T, (∀ g, (v g).val = (2^n : ℕ) • DescentPrincipal.inhom X (z n) g.val) ∧ χ v = 1) ∧
        ∀ (Q : X) (v : W → T), (∀ g, X.ρ g (2 • Q) = 2 • Q) →
          (∀ g, (v g).val = X.ρ g.val Q-Q) → χ v = 0 := by
  intro X T
  obtain ⟨W,_,test⟩ := finite_corrected_tower_test_with_torsion E
  refine ⟨W,?_⟩
  intro s nz two step
  obtain ⟨z,rep,tors,compat,miss⟩ := test s nz two step
  let v : W → T := fun g => ⟨DescentPrincipal.inhom X (z 0) g.val,tors 0 g.val⟩
  let H : AddSubgroup (W → T) :=
    { carrier := {u | ∃ Q : X, (∀ g, X.ρ g (2 • Q) = 2 • Q) ∧ ∀ g : W, (u g).val = X.ρ g.val Q-Q}
      zero_mem' := ⟨0,by simp,by simp⟩
      add_mem' := by
        rintro u w ⟨Q,hQ,uQ⟩ ⟨R,hR,wR⟩
        refine ⟨Q+R,fun g => by rw [nsmul_add,map_add,hQ,hR],fun g => ?_⟩
        change (u g).val + (w g).val = _
        rw [uQ,wR,map_add]; abel
      neg_mem' := by
        rintro u ⟨Q,hQ,uQ⟩
        refine ⟨-Q,fun g => by rw [smul_neg,map_neg,hQ],fun g => ?_⟩
        change -(u g).val = _
        rw [uQ,map_neg]; abel }
  have outside : v ∉ H := by
    rintro ⟨Q,hQ,eq⟩
    obtain ⟨g,hg,h⟩ := miss 0 Q (by simpa using hQ)
    exact h (by simpa using sub_eq_zero.mpr (eq ⟨g,hg⟩))
  obtain ⟨χ,kill,one⟩ := separating_character (fun (u : W → T) => by
    funext g; exact Subtype.ext (u g).property) H v outside
  refine ⟨z,χ,rep,?_,fun Q u hQ hu => kill (show u ∈ H from ⟨Q,hQ,hu⟩)⟩
  intro n
  refine ⟨v,fun g => ?_,one⟩
  induction n with
  | zero => simp [v]
  | succ n ih => rw [pow_succ,mul_smul,compat]; exact ih

end DyadicDescent
#print axioms DyadicDescent.finite_kummer_character

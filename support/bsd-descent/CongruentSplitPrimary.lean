import CongruentSplitModel
import IsogenyPrimaryFiniteness

/-! The nonexceptional split family detects two-primary finiteness for every
congruent-number parameter, over the same number field. -/
namespace DyadicDescent
open WeierstrassCurve AddCommGroup

private theorem finite_primary_of_injection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) (fin : Finite (primaryComponent B 2)) :
    Finite (primaryComponent A 2) := by
  let lift (x : primaryComponent A 2) : primaryComponent B 2 :=
    ⟨f x.val,by obtain ⟨k,h⟩ := x.property; exact ⟨k,by rw [← map_nsmul,h,map_zero]⟩⟩
  exact Finite.of_injective lift (fun _ _ h => Subtype.ext
    (hf (congrArg (fun z : primaryComponent B 2 => z.val) h)))

theorem congruent_split_primary_iff {K : Type} [Field K] [NumberField K] (n : K) (hn : n ≠ 0) :
    Finite (primaryComponent (descentModel (-6*n) (n^2)).tateShafarevich 2) ↔
      Finite (primaryComponent (descentModel 0 (-n^2)).tateShafarevich 2) := by
  let a := -6*n
  let b := n^2
  have hb : b ≠ 0 := pow_ne_zero _ hn
  have hd : a^2-4*b ≠ 0 := by
    rw [show a^2-4*b = 32*b by dsimp [a,b]; ring]
    exact mul_ne_zero (by norm_num) hb
  let D := descentModel (-2*a) (a^2-4*b)
  let W := descentModel 0 (-n^2)
  let C : VariableChange K := ⟨Units.mk0 2 (by norm_num),-4*n,0,0⟩
  have eq : C • D = W := (congruent_split_model n hn).2
  let : D.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    have disc : D.Δ = 2^18*n^6 := by
      simp [D,a,b,descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [disc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn))⟩
  let : W.IsElliptic := eq ▸ (inferInstance : (C • D).IsElliptic)
  obtain ⟨f,hf⟩ : ∃ f : D.tateShafarevich →+ W.tateShafarevich, Function.Injective f :=
    eq ▸ BSDRootTransport.sha_embedding_of_variable_change D C
  obtain ⟨g,hg,_⟩ := BSDRootTransport.sha_embedding_of_point_map D W C eq
  exact (descent_primary_orders a b hb hd).1.trans
    ⟨finite_primary_of_injection g hg,finite_primary_of_injection f hf⟩

/-- Even the pointed, nonexceptional no-tower assertion over a single field
implies two-primary finiteness for every congruent-number curve over it. -/
theorem congruent_primary_of_pointed_no_tower {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (pointed : ∀ (E : Affine K) [E.IsElliptic], E.j ≠ 1728 →
      (∃ P : E.Point, P ≠ 0 ∧ 2 • P = 0) →
      ¬ ∃ s : ℕ → E.tateShafarevich, s 0 ≠ 0 ∧ 2 • s 0 = 0 ∧ ∀ i, 2 • s (i+1) = s i)
    (n : K) (hn : n ≠ 0) :
    Finite (primaryComponent (descentModel 0 (-n^2)).tateShafarevich 2) := by
  let E := descentModel (-6*n) (n^2)
  let : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    have disc : E.Δ = 512*n^6 := by
      simp [E,descentModel,WeierstrassCurve.Δ,b₂,b₄,b₆,b₈]
      ring
    rw [disc]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn))⟩
  have smooth : E.Nonsingular 0 0 := by
    apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero E.isUnit_Δ.ne_zero).mp
    exact (model_eq ..).mpr (by ring)
  apply (congruent_split_primary_iff n hn).mp
  apply Set.finite_coe_iff.mpr ((numberField_no_tower_iff_finite E).mp ?_)
  apply pointed E (fun h => (congruent_split_model n hn).1 ((j_eq_1728_iff_c6_zero E).mp h))
  refine ⟨.some 0 0 smooth,Affine.Point.some_ne_zero smooth,?_⟩
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  simp [E,descentModel,Affine.negY]

end DyadicDescent
#print axioms DyadicDescent.congruent_split_primary_iff
#print axioms DyadicDescent.congruent_primary_of_pointed_no_tower

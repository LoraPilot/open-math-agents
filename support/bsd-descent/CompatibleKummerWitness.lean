import NumberFieldTowerCoset

/-! A single fixed point without a fixed half realizes compatible
full-order Kummer displacements at every depth. -/
namespace DyadicDescent

theorem fixed_half_obstruction_iff_tower {A : Type*} [AddCommGroup A]
    (F : A →+ A) (fix : ∀ T : A, (2 : ℕ) • T = 0 → F T = T)
    (div : ∀ P : A, ∃ Q : A, (2 : ℕ) • Q = P) (P : A) (fixed : F P = P) :
    (¬ ∃ R : A, F R = R ∧ 2 • R = P) ↔
      ∃ Q : ℕ → A, 2 • Q 0 = P ∧ (∀ n, 2 • Q (n+1) = Q n) ∧
        ∀ n, addOrderOf (F (Q n) - Q n) = 2^(n+1) := by
  constructor
  · intro nohalf
    let Q : ℕ → A := Nat.rec (div P).choose (fun _ q => (div q).choose)
    have base : 2 • Q 0 = P := (div P).choose_spec
    have step (n : ℕ) : 2 • Q (n+1) = Q n := (div (Q n)).choose_spec
    have nz : F (Q 0) - Q 0 ≠ 0 := fun h => nohalf ⟨Q 0,sub_eq_zero.mp h,base⟩
    refine ⟨Q,base,step,TowerSplitting.level_order (fun n => F (Q n) - Q n) nz ?_ ?_⟩
    · rw [nsmul_sub,←map_nsmul,base,fixed,sub_self]
    · intro n
      rw [nsmul_sub,←map_nsmul,step]
  · rintro ⟨Q,base,_,order⟩
    simpa only [Nat.zero_add,pow_one,base] using
      (detecting_kummer_point_has_no_fixed_half F fix 0 (Q 0) (order 0)).2


open WeierstrassCurve
open scoped Classical

/-- Kummer coboundaries from a point with no rational half exhibit full
dyadic order on one element fixing E[2], even though their classes vanish. -/
theorem principal_tower_detection {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] (P : E.galoisRepresentation)
    (fixed : ∀ g, E.galoisRepresentation.ρ g P = P)
    (nohalf : ¬ ∃ R : E.galoisRepresentation,
      (∀ g, E.galoisRepresentation.ρ g R = R) ∧ 2 • R = P) :
    ∃ (σ : Field.absoluteGaloisGroup K) (Q : ℕ → E.galoisRepresentation),
      (∀ T : E.galoisRepresentation, (2 : ℕ) • T = 0 → E.galoisRepresentation.ρ σ T = T) ∧
      2 • Q 0 = P ∧ (∀ n, 2 • Q (n+1) = Q n) ∧
      ∀ n, addOrderOf (E.galoisRepresentation.ρ σ (Q n) - Q n) = 2^(n+1) := by
  let X := E.galoisRepresentation
  have div (V : X) : ∃ W : X, (2 : ℕ) • W = V := by
    simpa only [two_nsmul] using geometric_half E V
  obtain ⟨B,hB⟩ := div P
  let c (g : Field.absoluteGaloisGroup K) := X.ρ g B - B
  have tors (g) : (2 : ℕ) • c g = 0 := by
    simp only [c,nsmul_sub,←map_nsmul,hB,fixed,sub_self,X]
  have mul (g h) : c (g*h) = c g + X.ρ g (c h) := by
    simp only [c,map_mul,map_sub]
    change X.ρ g (X.ρ h B)-B = _
    abel
  have ex : ∃ σ : Field.absoluteGaloisGroup K,
      (∀ T : X, (2 : ℕ) • T = 0 → X.ρ σ T = T) ∧ c σ ≠ 0 := by
    by_contra! h
    obtain ⟨T,ht,d⟩ := two_division_field_detects E c tors mul h
    apply nohalf
    refine ⟨B-T,fun g => ?_,by rw [nsmul_sub,hB,ht,sub_zero]⟩
    rw [map_sub]
    have eq := d g
    dsimp [c] at eq
    linear_combination (norm := abel) eq
  obtain ⟨σ,fix,ne⟩ := ex
  have localNo : ¬ ∃ R : X, X.ρ σ R = R ∧ 2 • R = P := by
    rintro ⟨R,hr,half⟩
    have d := fix (B-R) (by rw [nsmul_sub,hB,half,sub_self])
    rw [map_sub,hr,sub_left_inj] at d
    exact ne (sub_eq_zero.mpr d)
  obtain ⟨Q,b,s,o⟩ := (fixed_half_obstruction_iff_tower
    ((X.ρ σ).toLinearMap.toAddMonoidHom) fix div P (fixed σ)).mp localNo
  exact ⟨σ,Q,fix,b,s,o⟩

end DyadicDescent
#print axioms DyadicDescent.fixed_half_obstruction_iff_tower
#print axioms DyadicDescent.principal_tower_detection

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1
import Mathlib
-- Adapted from upstream weakBSD.R1.H2.R1.H1, Section 1 at b933f027.
namespace BSDRootTransport

open AlgebraicClosure (isAlgebraic isAlgClosed)
open CategoryTheory ContinuousCohomology ContRepresentation IsDedekindDomain Limits
  NumberField Polynomial TopRep WeierstrassCurve WeierstrassCurve.Affine
open Classical (choose choose_spec)
open ConcreteCategory (congr_hom bijective_of_isIso)
open Field.absoluteGaloisGroup (mul_toAlgHom)
open FractionalIdeal (spanSingleton spanSingleton_inv spanSingleton_pow spanSingleton_mul_spanSingleton
  spanSingleton_ne_zero_iff mem_spanSingleton_self coeIdeal_ne_zero canonicalEquiv canonicalEquiv_spanSingleton mem_one_iff)
open HeightOneSpectrum (valuation_of_algebraMap valuedAdicCompletion_eq_valuation' valuation_lt_one_iff_dvd)
open IntermediateField (adjoin subset_adjoin fixingSubgroup_isOpen adjoin_le_iff le_normalClosure
  finiteDimensional_adjoin fixingSubgroupEquiv normalClosure fixedField mem_bot)
open IsScalarTower (algebraMap_apply)
open QuotientGroup (mk_surjective map_mk mk_mul)
open Units (val_inv_eq_inv_val val_mul val_pow_eq_pow_val)
open scoped Classical Pointwise nonZeroDivisors

abbrev Kbar := AlgebraicClosure ℚ
abbrev Gℚ := Field.absoluteGaloisGroup ℚ
abbrev AC (F : Type) [Field F] := AlgebraicClosure F
abbrev Gal (F : Type) [Field F] := Field.absoluteGaloisGroup F
noncomputable abbrev gMap {F₁ F₂ : Type} [Field F₁] [Field F₂] (f : F₁ →+* F₂) := Field.absoluteGaloisGroup.map f
abbrev Spec (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev FId (K : Type) [Field K] [NumberField K] := FractionalIdeal (𝓞 K)⁰ K

/- Section 1: `VariableChange` invariance of `Sha[2]` and short integral models -/

section VariableChange

variable {F : Type*} [Field F]

abbrev tx (C : VariableChange F) (x : F) : F := (C.u : F) ^ 2 * x + C.r
abbrev ty (C : VariableChange F) (x y : F) : F := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

lemma vc_eq_iff (W : Affine F) (C : VariableChange F) (x y : F) :
    W.Equation (tx C x) (ty C x y) ↔ (C • W).Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  have hrel : ty C x y ^ 2 + W.a₁ * tx C x * ty C x y + W.a₃ * ty C x y -
      (tx C x ^ 3 + W.a₂ * tx C x ^ 2 + W.a₄ * tx C x + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
  change _ = 0 ↔ _ = 0; rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu)]

lemma vc_ns_iff (W : Affine F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.Nonsingular (tx C x) (ty C x y) ↔ (C • W).Nonsingular x y := by
  rw [← equation_iff_nonsingular, ← equation_iff_nonsingular]; exact vc_eq_iff W C x y

lemma vc_negY (W : Affine F) (C : VariableChange F) (x y : F) :
    W.negY (tx C x) (ty C x y) = ty C x ((C • W).negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [tx, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring

lemma vc_slope (W : Affine F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) = (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := (Y_eq_of_X_eq h₁ h₂ rfl).resolve_right hy
    subst hy12
    have hden : y₁ - (C • W).negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    set D := 2 * (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * (W.a₁ + 2 * C.s) * x₁ + (W.a₃ + C.r * W.a₁ + 2 * C.t)
    have h2 : y₁ - (C • W).negY x₁ y₁ = D / (C.u : F) ^ 3 := by
      simp only [D, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have hd : D ≠ 0 := fun h0 => hden (by rw [h2, h0, zero_div])
    have hy' : ty C x₁ y₁ ≠ W.negY (tx C x₁) (ty C x₁ y₁) := fun heq => hden <| by
      rw [vc_negY] at heq
      exact (mul_eq_zero.mp (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₁) = 0 by
        simp only [ty] at heq; linear_combination heq)).resolve_left (pow_ne_zero 3 hu)
    rw [slope_of_Y_ne rfl hy', slope_of_Y_ne rfl hy, vc_negY, h2]
    have h1 : ty C x₁ y₁ - ty C x₁ ((C • W).negY x₁ y₁) = D := by
      simp only [D, ty, negY, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    have h3 : 3 * tx C x₁ ^ 2 + 2 * W.a₂ * tx C x₁ + W.a₄ - W.a₁ * ty C x₁ y₁ =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) + C.s * D := by
      simp only [D, tx, ty, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
    rw [h1, h3]; field_simp [hu, hd]
  · have hx' : tx C x₁ ≠ tx C x₂ := fun heq => hx <| sub_eq_zero.mp <|
      (mul_eq_zero.mp (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at heq; linear_combination heq)).resolve_left (pow_ne_zero 2 hu)
    rw [slope_of_X_ne hx', slope_of_X_ne hx, show tx C x₁ - tx C x₂ = (C.u : F) ^ 2 * (x₁ - x₂) by simp only [tx]; ring]
    simp only [ty]; field_simp [hu, sub_ne_zero.mpr hx]; ring

noncomputable def vcPointHom (W : Affine F) [W.IsElliptic] (C : VariableChange F) :
    (C • W).Point →+ W.Point where
  toFun
    | .zero => .zero
    | .some x y h => .some (tx C x) (ty C x y) ((vc_ns_iff W C x y).mpr h)
  map_zero' := rfl
  map_add' P Q := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    cases P with
    | zero => simp only [← Point.zero_def, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp only [← Point.zero_def, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
        · rcases hxy with ⟨rfl, rfl⟩
          rw [Point.add_of_Y_eq rfl rfl, Point.add_of_Y_eq rfl (vc_negY W C x₁ y₂).symm]; rfl
        · have hxy' : ¬(tx C x₁ = tx C x₂ ∧ ty C x₁ y₁ = W.negY (tx C x₂) (ty C x₂ y₂)) := by
            rintro ⟨hx, hy⟩
            have hx' : x₁ = x₂ := sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 2 * (x₁ - x₂) = 0 by simp only [tx] at hx; linear_combination hx)).resolve_left (pow_ne_zero 2 hu)
            subst hx'; rw [vc_negY] at hy
            exact hxy ⟨rfl, sub_eq_zero.mp <| (mul_eq_zero.mp
              (show (C.u : F) ^ 3 * (y₁ - (C • W).negY x₁ y₂) = 0 by
                simp only [ty] at hy; linear_combination hy)).resolve_left (pow_ne_zero 3 hu)⟩
          rw [Point.add_some hxy, Point.add_some hxy']
          dsimp only; rw [Point.some.injEq, vc_slope W C h₁.1 h₂.1 hxy]
          set m := (C • W).slope x₁ x₂ y₁ y₂
          have hX : tx C ((C • W).addX x₁ x₂ m) = W.addX (tx C x₁) (tx C x₂) ((C.u : F) * m + C.s) := by
            simp only [tx, addX, variableChange_def, val_inv_eq_inv_val]; field_simp [hu]; ring
          refine ⟨hX, ?_⟩
          rw [addY, addY, ← hX, show W.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u : F) * m + C.s) =
            ty C ((C • W).addX x₁ x₂ m) ((C • W).negAddY x₁ x₂ y₁ m) by simp only [negAddY, ← hX, tx, ty]; ring, vc_negY]

noncomputable def vcPointMap (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂) :
    W₂.Point →+ W₁.Point := hW ▸ vcPointHom W₁ C

lemma vcPointMap_some (W₁ W₂ : Affine F) [W₁.IsElliptic] (C : VariableChange F) (hW : C • W₁ = W₂)
    (x y : F) (h : W₂.Nonsingular x y) :
    vcPointMap W₁ W₂ C hW (.some x y h) = .some (tx C x) (ty C x y) ((vc_ns_iff W₁ C x y).mpr (hW ▸ h)) := by
  subst hW; rfl

variable {K : Type} [Field K] [NumberField K]

noncomputable def vcTopRepHom (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic] (C : VariableChange K) (hC : C • E₁ = E₂) :
    E₂.galoisRepresentation ⟶ E₁.galoisRepresentation := by
  have : (E₁⁄(AlgebraicClosure K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  let CK := C.baseChange (AlgebraicClosure K)
  have hsmul : CK • (E₁⁄(AlgebraicClosure K)) = E₂⁄(AlgebraicClosure K) :=
    (WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure K)) hC)
  let A := E₂.galoisRepresentation; let B := E₁.galoisRepresentation
  let e0 := vcPointMap (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) CK hsmul
  let e : A →+ B := ⟨⟨e0, e0.map_zero⟩, e0.map_add⟩
  have : DiscreteTopology A := ⟨rfl⟩
  let fCLM : A →L[ℤ] B := ⟨e.toIntLinearMap, continuous_of_discreteTopology⟩
  refine ConcreteCategory.ofHom (C := TopRep ℤ (Gal K)) (X := A) (Y := B) ⟨fCLM, fun σ => ?_⟩
  ext P; cases P with
  | zero => change e0 (Point.map σ.toAlgHom 0) = Point.map σ.toAlgHom (e0 0); rw [map_zero, map_zero, map_zero]
  | some x y h =>
    let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K := σ.toAlgHom
    change e0 (Point.map φ (.some x y h)) = Point.map φ (e0 (.some x y h))
    have h1 := vcPointMap_some (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) CK hsmul x y h
    dsimp only [e0]; rw [Point.map_some, vcPointMap_some, h1, Point.map_some, Point.some.injEq]
    simp only [tx, ty, map_add, map_mul, map_pow, show φ (CK.u : AlgebraicClosure K) = (CK.u : AlgebraicClosure K) from φ.commutes (C.u : K),
      show φ CK.r = CK.r from φ.commutes C.r, show φ CK.s = CK.s from φ.commutes C.s,
      show φ CK.t = CK.t from φ.commutes C.t, and_self]

lemma vcTopRepHom_some (E₁ E₂ : Affine K) [E₁.IsElliptic] [E₂.IsElliptic] (C : VariableChange K) (hC : C • E₁ = E₂)
    (x y : AlgebraicClosure K) (h : (E₂⁄(AlgebraicClosure K)).Nonsingular x y) :
    ∃ h', (vcTopRepHom E₁ E₂ C hC).hom (Point.some x y h : E₂.galoisRepresentation) =
      Point.some (tx (C.baseChange (AlgebraicClosure K)) x) (ty (C.baseChange (AlgebraicClosure K)) x y) h' := by
  have : (E₁⁄(AlgebraicClosure K)).IsElliptic :=
    ⟨by change IsUnit (E₁.map _).Δ; rw [WeierstrassCurve.map_Δ]; exact E₁.isUnit_Δ.map _⟩
  exact ⟨_, vcPointMap_some (E₁⁄(AlgebraicClosure K)) (E₂⁄(AlgebraicClosure K)) (C.baseChange (AlgebraicClosure K))
    ((WeierstrassCurve.map_variableChange E₁ C _).trans (congrArg (·⁄(AlgebraicClosure K)) hC)) x y h⟩

def resIdHom {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X Y : TopRep ℤ H} (u : X ⟶ Y) :
    TopRep.res (ContinuousMonoidHom.id H : H →* H) X ⟶ Y :=
  ConcreteCategory.ofHom (C := TopRep ℤ H) (X := TopRep.res (ContinuousMonoidHom.id H : H →* H) X) (Y := Y) u.hom

theorem sha_embedding_with_coefficients (E : Affine K) [E.IsElliptic] (C : VariableChange K) :
    ∃ f : E.tateShafarevich →+ (C • E).tateShafarevich, Function.Injective f ∧
      ∀ x, (f x).val = (ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K))
        (resIdHom (vcTopRepHom (C • E) E C⁻¹ (inv_smul_smul C E))) 1).hom x.val := by
  have : (C • E).IsElliptic := inferInstance
  let f := vcTopRepHom (C • E) E C⁻¹ (inv_smul_smul C E)
  let g := vcTopRepHom E (C • E) C rfl
  have hgf : ∀ P : E.galoisRepresentation, g.hom (f.hom P) = P := fun P => by
    cases P with
    | zero => change g.hom (f.hom 0) = 0; simp
    | some x y h =>
      obtain ⟨h1, hh1⟩ := vcTopRepHom_some (C • E) E C⁻¹ (inv_smul_smul C E) x y h
      obtain ⟨h2, hh2⟩ := vcTopRepHom_some E (C • E) C rfl _ _ h1
      rw [hh1, hh2]; refine (Point.some.injEq _ _ _ _ _ _).mpr ?_
      let CK := C.baseChange (AlgebraicClosure K)
      have hinv : C⁻¹.baseChange (AlgebraicClosure K) = CK⁻¹ := (VariableChange.mapHom _).map_inv C
      change tx CK (tx (C⁻¹.baseChange (AlgebraicClosure K)) x) = x ∧
        ty CK (tx (C⁻¹.baseChange (AlgebraicClosure K)) x) (ty (C⁻¹.baseChange (AlgebraicClosure K)) x y) = y
      rw [hinv, VariableChange.inv_def]; simp only [tx, ty, val_inv_eq_inv_val]
      constructor <;> (field_simp [CK.u.ne_zero]; ring)
  let F1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom f) 1
  let G1 := ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K)) (resIdHom g) 1
  have hGF : CategoryStruct.comp F1 G1 = 𝟙 _ := by
    rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_id]; congr 1; ext P; exact hgf P
  have hsha : ∀ x : E.tateShafarevich, F1.hom x.1 ∈ (C • E).tateShafarevich := fun x => by
    have hnat : ∀ (L : Type) [Field L] [Algebra K L],
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom x.1 = 0 →
        (ContinuousCohomology.map (gMap (algebraMap K L)) (𝟙 _) 1).hom (F1.hom x.1) = 0 := fun L _ _ hx0 => by
      let φ := gMap (algebraMap K L)
      have hcomm : CategoryStruct.comp F1 (ContinuousCohomology.map φ (𝟙 _) 1) =
          CategoryStruct.comp (ContinuousCohomology.map φ (𝟙 _) 1)
            (ContinuousCohomology.map (ContinuousMonoidHom.id _) (resIdHom ((resFunctor (φ : Gal L →* (Gal K))).map f)) 1) := by
        rw [← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]; congr 1
      have hc := congr_hom hcomm x.1; simp only [ConcreteCategory.comp_apply] at hc; rw [hc, hx0, map_zero]
    exact ⟨(mem_tateShafarevich _ _ _ _).mpr fun v => hnat v.Completion ((mem_tateShafarevich _ _ _ _).mp x.2.1 v),
      (mem_tateShafarevich _ _ _ _).mpr fun v => hnat (v.adicCompletion K) ((mem_tateShafarevich _ _ _ _).mp x.2.2 v)⟩
  let F : E.tateShafarevich →+ (C • E).tateShafarevich :=
    { toFun := fun x => ⟨F1.hom x.val,hsha x⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  refine ⟨F, (fun x y eq => Subtype.ext ?_), fun _ => rfl⟩
  have hx := congr_hom hGF x.val
  have hy := congr_hom hGF y.val
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hx hy
  exact hx.symm.trans ((congrArg G1.hom (congrArg Subtype.val eq)).trans hy)
/-- The displayed change of variables induces an injective map on Sha in
the same direction as its geometric point morphism. -/
theorem sha_embedding_of_point_map (W E : Affine K) [W.IsElliptic] [E.IsElliptic]
    (C : VariableChange K) (eq : C • W = E) :
    ∃ f : E.tateShafarevich →+ W.tateShafarevich, Function.Injective f ∧
      ∀ x, (f x).val = (ContinuousCohomology.map (ContinuousMonoidHom.id (Gal K))
        (resIdHom (vcTopRepHom W E C eq)) 1).hom x.val := by
  obtain ⟨B,rfl⟩ := inv_surjective C
  have hw : B • E = W := by rw [← eq,smul_inv_smul]
  subst W
  exact sha_embedding_with_coefficients E B

theorem sha_embedding_of_variable_change (E : Affine K) [E.IsElliptic] (C : VariableChange K) :
    ∃ f : E.tateShafarevich →+ (C • E).tateShafarevich, Function.Injective f := by
  obtain ⟨f,inj,_⟩ := sha_embedding_with_coefficients E C
  exact ⟨f,inj⟩

end VariableChange
end BSDRootTransport
#print axioms BSDRootTransport.sha_embedding_of_variable_change

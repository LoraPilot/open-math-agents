import TwoTorsionInflation
import UniversalTwoTest

/-! Restriction to the two-division field loses no first cohomology classes
with coefficients in the geometric two-torsion of an elliptic curve over a number field. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch BSDResearch.TwoDescent
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
private abbrev G (K : Type) [Field K] := Field.absoluteGaloisGroup K
private noncomputable abbrev X (E : Affine K) := E.galoisRepresentation
private noncomputable abbrev T (E : Affine K) := (nsmulAddMonoidHom (α := X E) 2).ker

private theorem label_two_torsion (E : Affine K) [E.IsElliptic] :
    Nonempty (Fin 3 ≃ {P : T E // P ≠ 0}) := by
  let C := AlgebraicClosure K
  let W := E.baseChange C
  have h2 : (2 : C) ≠ 0 := two_ne_zero
  obtain ⟨a,b,c,roots⟩ := exists_twoDivRoots E (A := C) h2
  have hd : W.Δ ≠ 0 := by rw [show W.Δ = _ from bc_Δ (A := C) E]; exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have hab : a≠b := by rintro rfl; apply hd; rw [roots.Δ_eq]; ring
  have hac : a≠c := by rintro rfl; apply hd; rw [roots.Δ_eq]; ring
  have hbc : b≠c := by rintro rfl; apply hd; rw [roots.Δ_eq]; ring
  let e : Fin 3 → C := ![a,b,c]
  have inj : Function.Injective e := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [e,Ne.symm hab,Ne.symm hac,Ne.symm hbc]
  have root (i : Fin 3) : e i=a ∨ e i=b ∨ e i=c := by fin_cases i <;> simp [e]
  choose y ns eq tor using fun i => exists_two_torsion roots h2 (root i)
  let v (i) : T E := ⟨Affine.Point.some (e i) (y i) (ns i),tor i⟩
  have nz (i) : v i ≠ 0 := fun h => Affine.Point.some_ne_zero _ (congrArg Subtype.val h)
  let f (i) : {P : T E // P≠0} := ⟨v i,nz i⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j h => inj ?_,?_⟩⟩
  · exact (Affine.Point.some.inj (congrArg (fun p : {P : T E // P≠0} => p.val.val) h)).1
  · rintro ⟨⟨P,hP⟩,nzP⟩
    obtain h0 | ⟨x,Y,h,rfl,hx,hy⟩ := two_torsion_cases roots h2 P hP
    · exact False.elim (nzP (Subtype.ext h0))
    have pre : ∃ i, x=e i := hx.elim (fun h => ⟨0,h⟩) (fun h => h.elim (fun z => ⟨1,z⟩) (fun z => ⟨2,z⟩))
    obtain ⟨i,rfl⟩ := pre
    refine ⟨i,Subtype.ext (Subtype.ext ?_)⟩
    apply (Affine.Point.some.injEq ..).mpr
    refine ⟨rfl,?_⟩
    linear_combination ((eq i)-hy)/2

/-- Vanishing on automorphisms fixing E[2] implies an E[2]-valued
coboundary witness. Neither a rational two-torsion point nor a scalar-image
hypothesis is required. -/
theorem two_division_field_detects (E : Affine K) [E.IsElliptic] (c : G K → X E)
    (tors : ∀ g, (2 : ℕ) • c g=0) (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (vanish : ∀ g : G K, (∀ P : X E, (2 : ℕ) • P=0 → (X E).ρ g P=P) → c g=0) :
    ∃ P : X E, (2 : ℕ) • P=0 ∧ ∀ g, c g=(X E).ρ g P-P := by
  let e := (label_two_torsion E).some
  let v (i : Fin 3) : T E := (e i).val
  have vi : Function.Injective v := Subtype.val_injective.comp e.injective
  have cover (x : T E) : x=0 ∨ ∃ i, x=v i := by
    by_cases h : x=0
    · exact Or.inl h
    · exact Or.inr ⟨e.symm ⟨x,h⟩,(congrArg Subtype.val (e.apply_symm_apply ⟨x,h⟩)).symm⟩
  let act (g : G K) : T E →+ T E :=
    ((((X E).ρ g).toLinearMap.toAddMonoidHom).comp (T E).subtype).codRestrict _ (fun P => by
      change (2 : ℕ) • (X E).ρ g P.val=0
      rw [← map_nsmul,show (2 : ℕ) • P.val=0 from P.property,map_zero])
  have ac (g h) (P : T E) : act (g*h) P=act g (act h P) := by
    apply Subtype.ext; change (X E).ρ (g*h) P.val=_; rw [map_mul]; rfl
  have a1 (P : T E) : act 1 P=P := by apply Subtype.ext; change (X E).ρ 1 P.val=_; rw [map_one]; rfl
  have ai (g) : Function.Injective (act g) := by
    intro a b h
    have F (P : T E) : act g⁻¹ (act g P)=P := by rw [← ac,inv_mul_cancel,a1]
    exact (F _).symm.trans ((congrArg (act g⁻¹) h).trans (F _))
  let idx (g : G K) (i : Fin 3) := e.symm ⟨act g (v i),fun h =>
    (e i).property (ai g (h.trans (map_zero _).symm))⟩
  have ev (g i) : v (idx g i) = act g (v i) := congrArg Subtype.val (e.apply_symm_apply _)
  let p (g : G K) : Equiv.Perm (Fin 3) := Equiv.ofBijective (idx g) (Finite.injective_iff_bijective.mp
    (fun i j h => vi (ai g ((ev g i).symm.trans ((congrArg v h).trans (ev g j))))))
  let L : G K →* Equiv.Perm (Fin 3) :=
    { toFun := p
      map_one' := Equiv.ext fun i => vi ((ev 1 i).trans (a1 _))
      map_mul' := fun g h => Equiv.ext fun i => vi ((ev (g*h) i).trans
        ((ac g h _).trans ((congrArg (act g) (ev h i).symm).trans (ev g _).symm))) }
  let c' (g) : T E := ⟨c g,tors g⟩
  have ker (g) (h : L g=1) : c' g=0 := by
    apply Subtype.ext
    apply vanish; intro P hP
    let x : T E := ⟨P,hP⟩
    have id : act g x=x := by
      rcases cover x with z|⟨i,z⟩
      · rw [z,map_zero]
      · rw [z,← ev]; exact congrArg v (congrArg (fun t : Equiv.Perm (Fin 3) => t i) h)
    exact congrArg Subtype.val id
  have : Finite (T E) := Set.finite_coe_iff.mpr (by
    obtain ⟨u,v,w,he⟩ := exists_twoDivRoots E (A := AlgebraicClosure K) two_ne_zero
    exact finite_two_torsion he two_ne_zero)
  obtain ⟨Q,hQ⟩ := two_torsion_inflation
    (fun P : T E => Subtype.ext ((two_nsmul P.val).symm.trans P.property)) v vi cover L act
    (fun g i => (ev g i).symm) ac c' (fun g h => Subtype.ext (mul g h)) ker
  exact ⟨Q.val,Q.property,fun g => congrArg Subtype.val (hQ g)⟩

end DyadicDescent
#print axioms DyadicDescent.two_division_field_detects

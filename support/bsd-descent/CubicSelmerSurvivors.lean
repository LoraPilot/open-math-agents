import CyclicCubicFiniteCertificate
import SelmerTwoQuotient

/-! A cyclic cubic certificate obtained by filtering the first Selmer group
by liftability to one higher level. -/
namespace DyadicDescent
open WeierstrassCurve

theorem cyclic_cubic_finite_iff_selmer_survivors (E : Affine ℚ) [E.IsElliptic]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (base : {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite) :
    let D := E.baseChange L
    {x : D.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite ↔
      ∃ k : ℕ, Nat.card (selmerToFirst D k).range < Nat.card (selmerTwoToSha D).ker * 4 := by
  classical
  intro D
  let : D.IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  let : Finite ((nsmulAddMonoidHom (α := selmerCocycles D) 2).ker) :=
    Set.finite_coe_iff.mpr (by change {c : selmerCocycles D | 2 • c = 0}.Finite; simpa using finite_selmer_level D 1)
  let : Finite (SelmerTwo D) := Quotient.finite _
  constructor
  · intro fin
    let T := {x : D.tateShafarevich // ∃ j : ℕ, (2^j : ℕ) • x = 0}
    let : Finite T := Set.finite_coe_iff.mpr fin
    letI := Fintype.ofFinite T
    let k := Finset.univ.sup (fun x : T => Nat.find x.property)
    have bound (x : T) : (2^k : ℕ) • x.val = 0 :=
      OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.pow_smul_eq_zero_of_le
        (Finset.le_sup (f := fun x : T => Nat.find x.property) (Finset.mem_univ x)) (Nat.find_spec x.property)
    have same : (selmerToFirst D k).range = (selmerTwoToSha D).ker := by
      ext u
      rw [AddMonoidHom.mem_range,selmer_finite_lift_iff]
      constructor
      · rintro ⟨y,hy⟩
        have two := (selmer_dyadic_image D 1 (selmerTwoToSha D u)).mp ⟨u,rfl⟩
        have killed : (2^(k+1) : ℕ) • y = 0 := by rw [pow_succ',mul_smul,hy]; simpa using two
        exact hy.symm.trans (bound ⟨y,k+1,killed⟩)
      · intro hu
        exact ⟨0,(smul_zero _).trans hu.symm⟩
    refine ⟨k,?_⟩
    rw [same]
    have pos : 0 < Nat.card (selmerTwoToSha D).ker := Nat.card_pos
    exact (Nat.lt_mul_iff_one_lt_right pos).mpr (by decide)
  · rintro ⟨k,small⟩
    let S := (selmerToFirst D k).range
    let f := (selmerTwoToSha D).comp S.subtype
    have cover : (selmerTwoToSha D).ker ≤ S := fun u hu =>
      (selmer_finite_lift_iff D u k).mpr ⟨0,(smul_zero _).trans hu.symm⟩
    let e : f.ker ≃ (selmerTwoToSha D).ker :=
      { toFun := fun x => ⟨x.val.val,x.property⟩
        invFun := fun x => ⟨⟨x.val,cover x.property⟩,x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply cyclic_cubic_finite_certificate E L degree base 0 k f
    · intro x hx deep
      obtain ⟨u,hu⟩ := (selmer_dyadic_image D 1 x).mpr (by simpa using hx)
      exact ⟨⟨u,(selmer_finite_lift_iff D u k).mpr (hu.symm ▸ deep)⟩,hu⟩
    · rw [Nat.card_congr e]
      exact small

end DyadicDescent
#print axioms DyadicDescent.cyclic_cubic_finite_iff_selmer_survivors

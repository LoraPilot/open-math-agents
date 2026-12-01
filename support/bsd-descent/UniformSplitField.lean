import FiniteSplitPairs

/-! One finite extension splits both labels of every locally soluble pair on the model. -/
namespace DyadicDescent
open IsDedekindDomain NumberField
open scoped Classical

theorem uniform_split_twist_field_involutions {K : Type} [Field K] [NumberField K]
    (a B : K) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧ (∀ σ : L ≃ₐ[K] L, σ * σ = 1) ∧
      ∀ r d : Kˣ, (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) →
      IsSquare (algebraMap K L (r : K)) ∧ IsSquare (algebraMap K L (d : K)) := by
  classical
  let Q := Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range
  let S : Set (Q × Q) := {q | ∃ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d)=q ∧
    ∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d}
  let : Finite S := (finite_locally_soluble_split_pairs a B nb hd).to_subtype
  let root (q : Q) := (IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (q.out : K)) two_pos).choose
  have spec (q : Q) : (root q)^2=algebraMap K _ (q.out : K) :=
    (IsAlgClosed.exists_pow_nat_eq _ two_pos).choose_spec
  let A := Set.range (fun p : S => root p.val.1) ∪ Set.range (fun p : S => root p.val.2)
  let : Finite A := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  let L := IntermediateField.adjoin K A
  refine ⟨L,IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x),?_,?_⟩
  · intro σ
    suffices h : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id K L by
      exact AlgEquiv.ext (fun x => DFunLike.congr_fun h x)
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    let v : L := ⟨x,IntermediateField.subset_adjoin K A hx⟩
    have hs : ∃ k : K, v^2 = algebraMap K L k := by
      rcases hx with ⟨p,rfl⟩ | ⟨p,rfl⟩
      · exact ⟨_,Subtype.ext (spec p.val.1)⟩
      · exact ⟨_,Subtype.ext (spec p.val.2)⟩
    obtain ⟨k,hk⟩ := hs
    have eq : (σ v)^2 = v^2 := by rw [←map_pow,hk,σ.commutes]
    change σ (σ v) = v
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · rw [h,h]
    · rw [h,map_neg,h,neg_neg]
  · have lift (u : Kˣ) (q : Q) (eq : QuotientGroup.mk u=q) (mem : root q ∈ A) :
        IsSquare (algebraMap K L (u : K)) := by
      have same : QuotientGroup.mk u=(QuotientGroup.mk q.out : Q) := eq.trans (Quotient.out_eq q).symm
      obtain ⟨k,hk⟩ := QuotientGroup.eq_iff_div_mem.mp same
      have ratio := congrArg Units.val hk
      change ((k^2 : Kˣ) : K)=(u / q.out : Kˣ) at ratio
      rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val] at ratio
      let R : L := ⟨root q,IntermediateField.subset_adjoin K A mem⟩
      refine ⟨algebraMap K L (k : K)*R,Subtype.ext ?_⟩
      change algebraMap K (AlgebraicClosure K) (u : K)=
        (algebraMap K _ (k : K)*root q)*(algebraMap K _ (k : K)*root q)
      rw [←(eq_div_iff q.out.ne_zero).mp ratio,map_mul,map_pow,←spec]
      ring
    intro r d sol
    let p : S := ⟨(QuotientGroup.mk r,QuotientGroup.mk d),r,d,rfl,sol⟩
    exact ⟨lift r p.val.1 rfl (Or.inl ⟨p,rfl⟩),lift d p.val.2 rfl (Or.inr ⟨p,rfl⟩)⟩

theorem uniform_split_twist_field {K : Type} [Field K] [NumberField K]
    (a B : K) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      ∀ r d : Kˣ, (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) →
      IsSquare (algebraMap K L (r : K)) ∧ IsSquare (algebraMap K L (d : K)) := by
  obtain ⟨L,fin,_,split⟩ := uniform_split_twist_field_involutions a B nb hd
  exact ⟨L,fin,split⟩

end DyadicDescent
#print axioms DyadicDescent.uniform_split_twist_field_involutions
#print axioms DyadicDescent.uniform_split_twist_field

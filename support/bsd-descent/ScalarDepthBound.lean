import FiniteScalarIndex
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Multiplicity

/-! The dyadic part of the finite scalar loss is bounded linearly by the linear image index. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev R (m : ℕ) := ZMod (2^(m+1))
private abbrev V (m : ℕ) := R m × R m



private theorem val_of_exact_division {x a : ℕ} (nz : x≠0) (lo : 2^a ∣ x) (hi : ¬ 2^(a+1) ∣ x) :
    padicValNat 2 x=a := by
  have := (padicValNat_dvd_iff_le nz).mp lo
  have := mt (padicValNat_dvd_iff_le nz).mpr hi
  omega

theorem scalar_five_valuation {e : ℕ} (pe : 0<e) :
    padicValNat 2 (5^e-1)=2+padicValNat 2 e := by
  have large : 1<(5:ℕ)^e := Nat.one_lt_pow pe.ne' (by decide)
  have even := padicValNat.pow_two_sub_one (x:=5) (n:=2*e) (by decide) (by decide)
    (by positivity) (even_two_mul e)
  have prod : (5:ℕ)^(2*e)-1=(5^e-1)*(5^e+1) := by
    rw [mul_comm 2 e,pow_mul,pow_two]
    generalize (5:ℕ)^e = x at large ⊢
    have hxx : 1 ≤ x*x := by nlinarith
    zify [large.le,hxx]; ring
  rw [prod,padicValNat.mul (by omega) (by positivity),padicValNat.mul (by decide : (2:ℕ)≠0) pe.ne'] at even
  have mod4 : (5:ℕ)^e % 4=1 := by simp [Nat.pow_mod]
  have one : padicValNat 2 (5^e+1)=1 := by
    have lo : 2^1 ∣ 5^e+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hi : ¬ 2^2 ∣ 5^e+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have := (padicValNat_dvd_iff_le (by positivity : 5^e+1≠0)).mp lo
    have := mt (padicValNat_dvd_iff_le (by positivity : 5^e+1≠0)).mpr hi
    omega
  rw [one] at even
  have h6 : padicValNat 2 (5+1)=1 := val_of_exact_division (by decide) (by decide) (by decide)
  have h4 : padicValNat 2 (5-1)=2 := val_of_exact_division (by decide) (by decide) (by decide)
  have h2 : padicValNat 2 2=1 := val_of_exact_division (by decide) (by decide) (by decide)
  omega

theorem tower_relation_index_bound (E : Affine ℚ)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (m D : ℕ) (pos : 0<D) (z : cocycles (X E) 1) (rep : π _ 1 z=(s m).val) (tors : ∀ g, (2^(m+1) : ℕ) • DescentPrincipal.inhom _ z g=0)
    (basisMap : V m →+ X E)
    (covers : ∀ P : X E, (2^(m+1) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (ρ : G →* (V m ≃ₗ[R m] V m)) (finite : ρ.range.index≠0)
    (act : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    {ι : Type*} [Fintype ι] (Q : ι → X E) (a : ι → ℕ)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(m+1) : ℕ) • Q i)=(2^(m+1) : ℕ) • Q i)
    (rel : ∀ k : G, (∀ P : X E, (2^(m+1) : ℕ) • P=0 → (X E).ρ k P=P) →
      D • DescentPrincipal.inhom _ z k=∑ i, a i • ((X E).ρ k (Q i)-Q i)) :
    2^(m+1) ≤ 4*ρ.range.index*D := by
  obtain ⟨e,pe,le,h⟩ := annihilator_of_image_index E m D z tors basisMap covers ρ finite act Q a rat rel
  rw [rep] at h
  have down (n : ℕ) : (2^n : ℕ) • s n=s 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_smul,step,ih]
  have ord : addOrderOf (s m)=2^(m+1) := by
    apply addOrderOf_eq_prime_pow
    · rwa [down]
    · rw [pow_succ',mul_smul,down,bot]
  have kill : ((5^e-1)*D : ℕ) • s m=0 := Subtype.ext h
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  rw [ord] at dvd
  have large : 1<(5:ℕ)^e := Nat.one_lt_pow pe.ne' (by decide)
  have val := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by omega : 5^e-1≠0) pos.ne')).mp dvd
  rw [padicValNat.mul (by omega) pos.ne',scalar_five_valuation pe] at val
  have small : 2^(m+1) ∣ 4*e*D := by
    apply (padicValNat_dvd_iff_le (by positivity : 4*e*D≠0)).mpr
    rw [padicValNat.mul (by positivity) pos.ne',padicValNat.mul (by decide : 4≠0) pe.ne']
    have four : padicValNat 2 4=2 := val_of_exact_division (by decide) (by decide) (by decide)
    simpa only [four] using val
  exact (Nat.le_of_dvd (by positivity) small).trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left 4 le))

private theorem closure_integral (K : Type) [Field K] (x : AlgebraicClosure K) : IsIntegral K x :=
  Algebra.IsIntegral.isIntegral x

private theorem closure_galois (K : Type) [Field K] [NumberField K] : IsGalois K (AlgebraicClosure K) := IsGalois.mk

open scoped Classical in
/-- A scalar acting on a point forces a lower bound on every field of
definition, including the generally nonnormal field of both coordinates. -/
theorem scalar_point_field_lower_bound (E : Affine ℚ) (m e : ℕ) (pe : 0 < e)
    (x y : AlgebraicClosure ℚ) (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (order : addOrderOf (Affine.Point.some x y h) = 2^m) (s : G)
    (scalar : (X E).ρ s (Affine.Point.some x y h) = (5^e : ℕ) • Affine.Point.some x y h) :
    2^m ≤ 4*e*Module.finrank ℚ (IntermediateField.adjoin ℚ {x,y}) := by
  let K := IntermediateField.adjoin ℚ {x,y}
  let : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin_pair
    (closure_integral ℚ x) (closure_integral ℚ y)
  let : IsGalois ℚ (AlgebraicClosure ℚ) := closure_galois ℚ
  have idx := IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure ℚ) K
  obtain ⟨j,pj,le,mem⟩ := K.fixingSubgroup.exists_pow_mem_of_index_ne_zero
    (idx ▸ Module.finrank_pos.ne') s
  let T : X E := Affine.Point.some x y h
  have fix : (X E).ρ (s^j) T = T := by
    change Affine.Point.map (W' := E) (s^j).toAlgHom (.some x y h) = .some x y h
    erw [Affine.Point.map_some,Affine.Point.some.injEq]
    have fixes := (IntermediateField.mem_fixingSubgroup_iff _ _).mp mem
    exact ⟨fixes x (IntermediateField.subset_adjoin ℚ _ (by simp)),
      fixes y (IntermediateField.subset_adjoin ℚ _ (by simp))⟩
  have act (i : ℕ) : (X E).ρ (s^i) T = (5^(e*i) : ℕ) • T := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ' s,map_mul]
      change (X E).ρ s ((X E).ρ (s^i) T) = _
      rw [ih,map_nsmul,show (X E).ρ s T = (5^e : ℕ) • T from scalar,← mul_smul,Nat.mul_succ,pow_add]
  have big : 1 < (5 : ℕ)^(e*j) := Nat.one_lt_pow (Nat.mul_pos pe pj).ne' (by decide)
  have kill : (5^(e*j)-1 : ℕ) • T = 0 := by
    apply add_right_cancel (b := T)
    calc (5^(e*j)-1 : ℕ) • T + T = (5^(e*j)-1+1 : ℕ) • T := (succ_nsmul ..).symm
         _ = _ := by rw [Nat.sub_add_cancel big.le,← act,fix,zero_add]
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
  change addOrderOf (Affine.Point.some x y h) ∣ _ at dvd
  rw [order] at dvd
  have val := (padicValNat_dvd_iff_le (by omega : 5^(e*j)-1 ≠ 0)).mp dvd
  rw [scalar_five_valuation (Nat.mul_pos pe pj)] at val
  have small : 2^m ∣ 4*(e*j) := by
    apply (padicValNat_dvd_iff_le (by positivity : 4*(e*j) ≠ 0)).mpr
    rw [padicValNat.mul (by decide : 4≠0) (Nat.mul_pos pe pj).ne']
    rwa [show padicValNat 2 4 = 2 from val_of_exact_division (by decide) (by decide) (by decide)]
  rw [← idx] at le
  calc 2^m ≤ 4*(e*j) := Nat.le_of_dvd (by positivity) small
       _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (4*e) le

open scoped Classical in
theorem point_field_lower_bound_of_image_index (E : Affine ℚ) (m : ℕ)
    (basisMap : V m →+ X E)
    (covers : ∀ P : X E, (2^(m+1) : ℕ) • P=0 → ∃ p, basisMap p=P)
    (ρ : G →* (V m ≃ₗ[R m] V m)) (finite : ρ.range.index ≠ 0)
    (act : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    (x y : AlgebraicClosure ℚ) (h : (E.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (order : addOrderOf (Affine.Point.some x y h) = 2^(m+1)) :
    2^(m+1) ≤ 4*ρ.range.index*Module.finrank ℚ (IntermediateField.adjoin ℚ {x,y}) := by
  obtain ⟨e,pe,le,s,action⟩ := finite_scalar_of_index E m basisMap covers ρ finite act
  let T : X E := Affine.Point.some x y h
  have kill : (2^(m+1) : ℕ) • T = 0 := order ▸ addOrderOf_nsmul_eq_zero _
  have scalar := action T kill
  have split : 1+(5^e-1) = (5:ℕ)^e := by have := Nat.one_lt_pow pe.ne' (by decide : 1<5); omega
  have eq : (X E).ρ s T = (5^e : ℕ) • T := by
    conv_rhs => rw [← split,add_smul,one_smul]
    exact scalar
  exact (scalar_point_field_lower_bound E (m+1) e pe x y h order s eq).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 le))

end DyadicDescent
#print axioms DyadicDescent.tower_relation_index_bound
#print axioms DyadicDescent.scalar_point_field_lower_bound
#print axioms DyadicDescent.point_field_lower_bound_of_image_index

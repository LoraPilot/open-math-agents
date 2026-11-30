import LocalDecomposition
import Mathlib.NumberTheory.Padics.RingHoms

/-! Uniform local correction at 2 using one rational point of infinite order.
A Mattuck chart is supplied as an additive equivalence on a finite-index subgroup. -/

namespace DyadicDescent

private theorem padic_approx_multiple (A : ℤ_[2]) (nz : A≠0) (x : ℤ_[2]) (n : ℕ) :
    ∃ (k : ℕ) (y : ℤ_[2]), (2:ℤ_[2])^A.valuation*x=(k:ℤ_[2])*A+2^n*y := by
  let u := A.unitCoeff nz
  let b := (↑u⁻¹ : ℤ_[2])*x
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n b)
  refine ⟨b.appr n,A*y,?_⟩
  have ab : A*b=(2:ℤ_[2])^A.valuation*x := by
    conv_lhs => lhs; rw [A.unitCoeff_spec nz]
    change (↑u:ℤ_[2])*2^A.valuation*((↑u⁻¹:ℤ_[2])*x)=_
    calc
      _ = ((↑u:ℤ_[2])*(↑u⁻¹:ℤ_[2]))*(2^A.valuation*x) := by ring
      _ = _ := by rw [Units.mul_inv,one_mul]
  rw [← ab]
  linear_combination A*hy

/-- The multiplier is independent of both the local point and the requested
division depth. The correcting point is an integer multiple of the same P. -/
theorem uniform_dyadic_local_correction {B : Type*} [AddCommGroup B]
    (U : AddSubgroup B) [U.FiniteIndex] (chart : U ≃+ ℤ_[2])
    (P : B) (infinite : addOrderOf P=0) :
    ∃ D : ℕ, D≠0 ∧ ∀ (R : B) (n : ℕ), ∃ (k : ℕ) (S : B),
      D • R=k • P+(2^n : ℕ) • S := by
  let lift (R : B) : U := ⟨U.index • R,U.nsmul_index_mem R⟩
  let A := chart (lift P)
  have nz : A≠0 := by
    intro h
    have z : lift P=0 := chart.injective (h.trans (map_zero chart).symm)
    have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show U.index • P=0 from congrArg Subtype.val z)
    rw [infinite,zero_dvd_iff] at dvd
    exact AddSubgroup.FiniteIndex.index_ne_zero dvd
  refine ⟨2^A.valuation*U.index,mul_ne_zero (pow_ne_zero _ (by decide)) AddSubgroup.FiniteIndex.index_ne_zero,?_⟩
  intro R n
  obtain ⟨k,y,hy⟩ := padic_approx_multiple A nz (chart (lift R)) n
  have eq : (2^A.valuation : ℕ) • lift R = k • lift P + (2^n : ℕ) • chart.symm y := by
    apply chart.injective
    simpa only [map_add,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,chart.apply_symm_apply] using hy
  refine ⟨k*U.index,(chart.symm y).val,?_⟩
  simpa only [AddSubgroup.coe_nsmul,AddSubgroup.coe_add,lift,mul_smul] using congrArg Subtype.val eq

/-- At each finite level one coefficient works for every local automorphism
over the torsion field. Q is a division point of R, and H divides the chosen P. -/
theorem dyadic_correction_on_torsion_field {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (i : B →+ A) (U : AddSubgroup B) [U.FiniteIndex] (chart : U ≃+ ℤ_[2])
    (P : B) (infinite : addOrderOf P=0) :
    ∃ D : ℕ, D≠0 ∧ ∀ (n : ℕ) (R : B), ∃ k : ℕ,
      ∀ (Q H : A), (2^n : ℕ) • Q=i R → (2^n : ℕ) • H=i P →
      ∀ action : A →+ A, (∀ r, action (i r)=i r) →
      (∀ T : A, (2^n : ℕ) • T=0 → action T=T) →
      D • (action Q-Q)=k • (action H-H) := by
  obtain ⟨D,nz,approx⟩ := uniform_dyadic_local_correction U chart P infinite
  refine ⟨D,nz,fun n R => ?_⟩
  obtain ⟨k,S,eq⟩ := approx R n
  refine ⟨k,fun Q H hQ hH action fixB fixT => ?_⟩
  have h : (2^n : ℕ) • (D • Q-k • H-i S)=0 := by
    simp only [nsmul_sub,smul_comm (2^n) D,smul_comm (2^n) k,hQ,hH,← map_nsmul]
    rw [eq,map_add]
    abel
  have f := fixT _ h
  simp only [map_sub,map_nsmul,fixB] at f
  simp only [nsmul_sub]
  linear_combination (norm := abel) f

end DyadicDescent
#print axioms DyadicDescent.uniform_dyadic_local_correction
#print axioms DyadicDescent.dyadic_correction_on_torsion_field

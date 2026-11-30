import KummerSubgroupCentralizer
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A bound on the joint kernel produces an explicit coefficient relation on the whole group. -/

namespace DyadicDescent

theorem bounded_kernel_coefficients {n : ℕ} {ι A : Type*} [Fintype ι] [AddGroup A]
    (t : ZMod n) (d B : ℕ) (H : AddSubgroup (ι → ZMod n × ZMod n))
    (depth : ∀ P : ι → ZMod n × ZMod n, d • P ∈ H)
    (F : A →+ H) (onto : Function.Surjective F) (c : A →+ (ZMod n × ZMod n))
    (bound : ∀ k, F k=0 → B • c k=0)
    (upper : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1+t*((F k).val i).2,((F k).val i).2)) ∧
      c l=((c k).1+t*(c k).2,(c k).2))
    (lower : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1,((F k).val i).2+t*((F k).val i).1)) ∧
      c l=((c k).1,(c k).2+t*(c k).1)) :
    ∃ a : ι → ZMod n, ∀ k, t • (d • (B • c k))=∑ i, (t*a i) • (F k).val i := by
  let C := (nsmulAddMonoidHom (α := ZMod n × ZMod n) B).comp c
  let L := QuotientAddGroup.lift F.ker C (fun k hk => bound k hk)
  let e := QuotientAddGroup.quotientKerEquivOfSurjective F onto
  let b := L.comp e.symm.toAddMonoidHom
  have factor (k : A) : b (F k)=B • c k := by
    change L (e.symm (e (QuotientAddGroup.mk k)))=_
    rw [e.symm_apply_apply]; rfl
  obtain ⟨a,ha⟩ := coefficients_on_kummer_subgroup t d H depth b (by
    intro P R h
    obtain ⟨k,rfl⟩ := onto P
    obtain ⟨l,hl,cl⟩ := upper k
    have hlR : F l=R := Subtype.ext (funext fun i => (hl i).trans (h i).symm)
    rw [← hlR,factor,factor,cl]
    ext <;> simp [nsmul_eq_mul]; ring) (by
    intro P R h
    obtain ⟨k,rfl⟩ := onto P
    obtain ⟨l,hl,cl⟩ := lower k
    have hlR : F l=R := Subtype.ext (funext fun i => (hl i).trans (h i).symm)
    rw [← hlR,factor,factor,cl]
    ext <;> simp [nsmul_eq_mul]; ring)
  exact ⟨a,fun k => (factor k) ▸ ha (F k)⟩

theorem surviving_value_of_coefficient_depth {n : ℕ} {ι A : Type*} [Fintype ι] [AddGroup A]
    (t d B j : ℕ) (H : AddSubgroup (ι → ZMod n × ZMod n))
    (depth : ∀ P : ι → ZMod n × ZMod n, d • P ∈ H)
    (F : A →+ H) (onto : Function.Surjective F) (c : A →+ (ZMod n × ZMod n))
    (upper : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1+t*((F k).val i).2,((F k).val i).2)) ∧
      c l=((c k).1+t*(c k).2,(c k).2))
    (lower : ∀ k, ∃ l, (∀ i, (F l).val i=(((F k).val i).1,((F k).val i).2+t*((F k).val i).1)) ∧
      c l=((c k).1,(c k).2+t*(c k).1))
    (obstruction : ∀ (D : ℕ) (a : ι → ZMod n),
      (∀ k, D • c k=∑ i, a i • (F k).val i) → 2^j ∣ D)
    (small : ¬ 2^j ∣ t*d*B) :
    ∃ k, F k=0 ∧ B • c k≠0 := by
  by_contra! bounded
  obtain ⟨a,ha⟩ := bounded_kernel_coefficients (t : ZMod n) d B H depth F onto c bounded upper lower
  apply small
  apply obstruction _ (fun i => (t : ZMod n)*a i)
  intro k
  simpa only [mul_smul,Nat.cast_smul_eq_nsmul] using ha k

end DyadicDescent
#print axioms DyadicDescent.surviving_value_of_coefficient_depth

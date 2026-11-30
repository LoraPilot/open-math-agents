import GeneralQuarticClass
import GeneralRestrictionQuartic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace DyadicDescent
open CategoryTheory WeierstrassCurve.Affine ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical Valued

def LocallySolubleQuartic {K : Type} [Field K] (V : Type) [Field V] [Algebra K V]
    (a b r : K) : Prop :=
  ∃ u v w : V, (u ≠ 0 ∨ v ≠ 0) ∧ algebraMap K V r*w^2=(algebraMap K V r)^2*u^4-
    2*algebraMap K V a*algebraMap K V r*u^2*v^2+((algebraMap K V a)^2-4*algebraMap K V b)*v^4

/-- Swapping the two homogeneous parameters exchanges the two complementary descent factors. -/
theorem locallySolubleQuartic_complement {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b r : K) (hr : r ≠ 0) (hd : a^2-4*b ≠ 0) :
    LocallySolubleQuartic V a b r ↔ LocallySolubleQuartic V a b ((a^2-4*b)/r) := by
  have swap (d : K) (hn : d ≠ 0) (sol : LocallySolubleQuartic V a b d) :
      LocallySolubleQuartic V a b ((a^2-4*b)/d) := by
    obtain ⟨u,v,w,n,H⟩ := sol
    refine ⟨v,u,w,n.symm,?_⟩
    simp only [map_div₀,map_sub,map_pow,map_mul,map_ofNat]
    field_simp [(map_ne_zero (algebraMap K V)).mpr hn]
    linear_combination ((algebraMap K V a)^2-4*algebraMap K V b)*H
  refine ⟨swap r hr,fun sol => ?_⟩
  simpa [div_div_eq_mul_div,hd] using swap _ (div_ne_zero hd hr) sol

/-- Changing the squareclass representative preserves solubility over every extension. -/
theorem locallySolubleQuartic_mul_square {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b r c : K) (hc : c ≠ 0) :
    LocallySolubleQuartic V a b (r*c^2) ↔ LocallySolubleQuartic V a b r := by
  have scale (d k : K) (nk : k ≠ 0) (sol : LocallySolubleQuartic V a b (d*k^2)) :
      LocallySolubleQuartic V a b d := by
    obtain ⟨u,v,w,n,H⟩ := sol
    refine ⟨algebraMap K V k*u,v,algebraMap K V k*w,
      n.imp (mul_ne_zero ((map_ne_zero _).mpr nk)) id,?_⟩
    simp only [map_mul,map_pow] at H
    linear_combination H
  refine ⟨scale r c hc,fun sol => scale _ c⁻¹ (inv_ne_zero hc) ?_⟩
  simpa [←mul_assoc,←mul_pow,hc] using sol

set_option maxHeartbeats 1500000 in
theorem quadratic_mem_sha_iff {K : Type} [Field K] [NumberField K]
    (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hr : r ≠ 0)
    (t : AlgebraicClosure K) (nt : t ≠ 0) (tr : t^2=algebraMap K _ r)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) :
    π _ 1 z ∈ (descentModel a b).tateShafarevich ↔
      (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b r) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) a b r) := by
  let infChar (v : InfinitePlace K) : CharZero v.Completion := Algebra.charZero_of_charZero K _
  let finChar (v : HeightOneSpectrum (𝓞 K)) : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  constructor
  · intro S
    constructor
    all_goals
      intro v
      apply quartic_of_restriction a b r hb hd hr t tr z hT hz
    · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.1 v
    · exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.2 v
  · rintro ⟨inf,fin⟩
    constructor
    all_goals
      apply (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr
      intro v
    · obtain ⟨u,v',w,n,H⟩ := inf v
      let _ : NontriviallyNormedField v.Completion := {
        (inferInstance : NormedField v.Completion) with
        non_trivial := by
          refine ⟨((WithAbs.equiv v.1).symm (2 : K) : v.Completion),?_⟩
          rw [InfinitePlace.Completion.norm_coe, RingEquiv.apply_symm_apply]
          have h := v.map_natCast 2
          norm_num at h ⊢
          linarith }
      have dense : DenseRange (algebraMap K v.Completion) := by
        apply (InfinitePlace.Completion.denseRange_coe v).mono
        rintro _ ⟨y,rfl⟩
        exact ⟨WithAbs.equiv v.1 y,rfl⟩
      exact restriction_zero_of_local_quartic (K := K) (V := v.Completion) dense
        a b r hb hd hr t nt tr z hT hz u v' w n H
    · obtain ⟨u,v',w,n,H⟩ := fin v
      exact restriction_zero_of_local_quartic (K := K) (V := v.adicCompletion K) (v.denseRange_algebraMap K)
        a b r hb hd hr t nt tr z hT hz u v' w n H

/-- Nonzero forward-kernel classes exist exactly when a descent quartic fails the Hasse principle. -/
theorem nonzero_descent_kernel_iff {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    (∃ S : (descentModel a b).tateShafarevich, S ≠ 0 ∧ descentShaHom a b hb hd S = 0) ↔
      ∃ r : K, r ≠ 0 ∧ (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b r) ∧
        (∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) a b r) ∧
        ¬ LocallySolubleQuartic K a b r := by
  have nt {r : K} {t : AlgebraicClosure K} (hr : r ≠ 0) (tr : t^2=algebraMap K _ r) : t ≠ 0 := by
    rintro rfl
    exact hr (by simpa using tr.symm)
  constructor
  · rintro ⟨S,ns,kill⟩
    obtain ⟨z,rep,hT,r,t,hr,tr,hz⟩ := descent_kernel_quadratic a b hb hd S kill
    obtain ⟨inf,fin⟩ := (quadratic_mem_sha_iff a b r hb hd hr t (nt hr tr) tr z hT hz).mp
      (rep.symm ▸ S.property)
    refine ⟨r,hr,inf,fin,fun sol => ns (Subtype.ext ?_)⟩
    rw [←rep]
    exact (quadratic_class_zero_iff_quartic a b r hb hd t (nt hr tr) tr z hT hz).mpr sol
  · rintro ⟨r,hr,inf,fin,obstruction⟩
    obtain ⟨t,tr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) r)
      (n := 2) (by decide)
    obtain ⟨hT,z,hz,kill⟩ := quadratic_kernel_cocycle a b hb hd r t (nt hr tr) tr
    have mem := (quadratic_mem_sha_iff a b r hb hd hr t (nt hr tr) tr z hT hz).mpr ⟨inf,fin⟩
    refine ⟨⟨_,mem⟩,fun zero => obstruction ?_,Subtype.ext kill⟩
    exact (quadratic_class_zero_iff_quartic a b r hb hd t (nt hr tr) tr z hT hz).mp
      (congrArg Subtype.val zero)

/-- One obstructed quartic represents the bottom class at every level of the given sequence. -/
def PersistentQuartic {K : Type} [Field K] [NumberField K] (a b : K)
    (S : ℕ → (descentModel a b).tateShafarevich) : Prop :=
    ∃ r : K, r ≠ 0 ∧ (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b r) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) a b r) ∧
      ¬ LocallySolubleQuartic K a b r ∧
      ∃ t : AlgebraicClosure K, t^2 = algebraMap K _ r ∧
        ∃ hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0,
        ∃ z : cocycles (descentModel a b).galoisRepresentation 1,
        (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          if g.toAlgHom t=t then 0 else Point.some 0 0 hT) ∧
        ∀ n, π _ 1 z = (2^n : ℕ) • (S n).val

/-- A forward-kernel tower gives a Hasse failure whose class survives at every dyadic depth. -/
theorem quartic_of_kernel_tower {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich)
    (ns : S 0 ≠ 0) (kill : descentShaHom a b hb hd (S 0) = 0)
    (half : ∀ n, 2 • S (n+1) = S n) :
    PersistentQuartic a b S := by
  obtain ⟨z,rep,hT,r,t,hr,tr,hz⟩ := descent_kernel_quadratic a b hb hd (S 0) kill
  have nt : t ≠ 0 := by rintro rfl; exact hr (by simpa using tr.symm)
  obtain ⟨inf,fin⟩ := (quadratic_mem_sha_iff a b r hb hd hr t nt tr z hT hz).mp
    (rep.symm ▸ (S 0).property)
  refine ⟨r,hr,inf,fin,fun sol => ns (Subtype.ext ?_),t,tr,hT,z,hz,fun n => ?_⟩
  · rw [←rep]
    exact (quadratic_class_zero_iff_quartic a b r hb hd t nt tr z hT hz).mpr sol
  · have h : S 0 = (2^n : ℕ) • S n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,mul_smul,half,←ih]
    exact rep.trans (congrArg Subtype.val h)

theorem persistent_quartic_of_tower {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich) (ns : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (half : ∀ n, 2 • S (n+1) = S n) :
    PersistentQuartic a b S ∨
      PersistentQuartic (-2*a) (a^2-4*b) (fun n => descentShaHom a b hb hd (S n)) := by
  by_cases kill : descentShaHom a b hb hd (S 0) = 0
  · exact Or.inl (quartic_of_kernel_tower a b hb hd S ns kill half)
  · have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
      rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]; exact mul_ne_zero (by norm_num) hb
    apply Or.inr
    apply quartic_of_kernel_tower _ _ hd hd' _ kill
    · change descentShaHom a b hb hd (S 0) ∈ (descentShaHom _ _ hd hd').ker
      rw [←dual_sha_kernel_eq_second a b hb hd hd']
      exact (descent_dual_after_forward a b hb hd _).trans two
    · intro n; rw [←map_nsmul,half]

/-- Label all forward-kernel classes at once, with a global quartic test for equality. -/
theorem sha_kernel_quartic_labels {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∃ d : (descentShaHom a b hb hd).ker → K,
      (∀ S, d S ≠ 0 ∧ (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b (d S)) ∧
        ∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) a b (d S)) ∧
      ∀ S T, S = T ↔ LocallySolubleQuartic K a b (d S*d T) := by
  classical
  let A := (descentShaHom a b hb hd).ker
  have represent (S : A) := descent_kernel_quadratic a b hb hd S.val S.property
  choose z rep hT d t nd root values using represent
  have nt (S : A) : t S ≠ 0 := by
    intro zero
    exact nd S (by simpa [zero] using (root S).symm)
  refine ⟨d,fun S => ⟨nd S,?_⟩,fun S T => ?_⟩
  · exact (quadratic_mem_sha_iff a b (d S) hb hd (nd S) (t S) (nt S) (root S) (z S) (hT S) (values S)).mp
      ((rep S).symm ▸ S.val.property)
  · have eq := quadratic_classes_eq_iff_product_quartic a b _ _ hb hd _ _ (nt S) (nt T)
      (root S) (root T) (z S) (z T) (hT S) (values S) (values T)
    rw [rep S,rep T] at eq
    exact (show S = T ↔ S.val.val = T.val.val from
      ⟨fun h => h ▸ rfl, fun h => Subtype.ext (Subtype.ext h)⟩).trans eq

end DyadicDescent
#print axioms DyadicDescent.quadratic_mem_sha_iff
#print axioms DyadicDescent.nonzero_descent_kernel_iff
#print axioms DyadicDescent.quartic_of_kernel_tower
#print axioms DyadicDescent.persistent_quartic_of_tower
#print axioms DyadicDescent.sha_kernel_quartic_labels

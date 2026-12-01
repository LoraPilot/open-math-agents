import PersistentDualLift
import QuarticShaMembership

namespace DyadicDescent
open NumberField IsDedekindDomain

/-- The correction surviving every depth has a second-descent quartic label;
it is globally soluble exactly when the prescribed lift itself is the tower lift. -/
theorem persistent_correction_quartic {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (S : ℕ → (descentModel a b).tateShafarevich) (half : ∀ n, 2 • S (n+1)=S n)
    (W : (descentModel (-2*a) (a^2-4*b)).tateShafarevich)
    (lift : descentDualShaHom a b hb hd W=S 0) :
    ∃ r : K, r ≠ 0 ∧
      (∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion (-2*a) (a^2-4*b) r) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), LocallySolubleQuartic (v.adicCompletion K) (-2*a) (a^2-4*b) r) ∧
      (LocallySolubleQuartic K (-2*a) (a^2-4*b) r ↔
        ∀ n, W=(2^n : ℕ) • descentShaHom a b hb hd (S (n+1))) := by
  obtain ⟨D,all⟩ := persistent_dual_lift_correction a b hb hd S half W lift
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  have kill := (SetLike.ext_iff.mp (dual_sha_kernel_eq_second a b hb hd hd') D.val).mp D.property
  obtain ⟨z,rep,hT,r,t,nr,tr,val⟩ := descent_kernel_quadratic _ _ hd hd' D.val kill
  have nt : t ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  obtain ⟨inf,fin⟩ := (quadratic_mem_sha_iff _ _ r hd hd' nr t nt tr z hT val).mp
    (rep.symm ▸ D.val.property)
  refine ⟨r,nr,inf,fin,?_⟩
  have criterion : D.val.val=0 ↔ LocallySolubleQuartic K (-2*a) (a^2-4*b) r :=
    rep ▸ quadratic_class_zero_iff_quartic _ _ r hd hd' t nt tr z hT val
  rw [←criterion]
  constructor
  · intro h n
    have dz : D.val=0 := Subtype.ext h
    simpa [dz] using all n
  · intro h
    have eq := (all 0).trans (h 0).symm
    have dz : D.val=0 := add_left_cancel (eq.trans (add_zero W).symm)
    exact congrArg Subtype.val dz

end DyadicDescent
#print axioms DyadicDescent.persistent_correction_quartic

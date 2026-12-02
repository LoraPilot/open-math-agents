import UniformShaIsogenyDepth

/-! A single finite descent level detects arbitrary two-divisibility on both
isogeny kernels of a fixed pointed model. -/
namespace DyadicDescent

private theorem kernel_depth_cutoff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) [Finite f.ker] :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : f.ker, (∃ y : A, (2^n : ℕ) • y = x.val) ↔
      ∀ k : ℕ, ∃ y : A, (2^k : ℕ) • y = x.val := by
  classical
  let hit (x : f.ker) (n : ℕ) := ∃ y : A, (2^n : ℕ) • y = x.val
  have detects (x : f.ker) : ∃ k, ¬hit x k ∨ ∀ j, hit x j := by
    by_cases h : ∀ j, hit x j
    · exact ⟨0,Or.inr h⟩
    · obtain ⟨k,hk⟩ := not_forall.mp h
      exact ⟨k,Or.inl hk⟩
  choose level test using detects
  obtain ⟨N,bound⟩ := (Set.finite_range level).bddAbove
  refine ⟨N,fun n hn x => ⟨?_,fun h => h n⟩⟩
  rintro ⟨y,hy⟩
  apply (test x).resolve_left
  apply not_not.mpr
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ((bound (Set.mem_range_self x)).trans hn)
  exact ⟨(2^m : ℕ) • y,by rw [←mul_smul,←pow_add,←hm,hy]⟩

theorem sha_kernel_depth_cutoff {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    let F := descentShaHom a b hb hd
    let G := descentDualShaHom a b hb hd
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ x : F.ker, (∃ y, (2^n : ℕ) • y = x.val) ↔ ∀ k : ℕ, ∃ y, (2^k : ℕ) • y = x.val) ∧
      (∀ x : G.ker, (∃ y, (2^n : ℕ) • y = x.val) ↔ ∀ k : ℕ, ∃ y, (2^k : ℕ) • y = x.val) := by
  intro F G
  let : Finite F.ker := finite_forward_sha_kernel a b hb hd
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  let : Finite G.ker := by
    change Finite (descentDualShaHom a b hb hd).ker
    rw [dual_sha_kernel_eq_second a b hb hd hd']
    exact finite_forward_sha_kernel (-2*a) (a^2-4*b) hd hd'
  obtain ⟨M,forward⟩ := kernel_depth_cutoff F
  obtain ⟨N,dual⟩ := kernel_depth_cutoff G
  exact ⟨max M N,fun n hn => ⟨forward n ((le_max_left ..).trans hn),
    dual n ((le_max_right ..).trans hn)⟩⟩

end DyadicDescent
#print axioms DyadicDescent.sha_kernel_depth_cutoff

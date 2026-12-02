import CubicGrowthAfterRestriction

/-! Detect quadratic growth using only the two-torsion admitting coherent halves. -/
namespace DyadicDescent
open WeierstrassCurve

private def lifts {A : Type*} [AddCommGroup A] (x : A) :=
  ∃ t : ℕ → A, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n

private theorem layer_bound {A : Type*} [AddCommGroup A]
    (small : ∀ s : Finset A, (∀ x ∈ s, 2 • x = 0 ∧ lifts x) → s.card ≤ 2)
    (n : ℕ) (s : Finset A) (hs : ∀ x ∈ s, (2^n : ℕ) • x = 0 ∧ lifts x) : s.card ≤ 2^n := by
  classical
  induction n generalizing s with
  | zero =>
    apply le_trans (Finset.card_le_card (show s ⊆ {0} from fun x hx => by simpa using (hs x hx).1))
    simp
  | succ n ih =>
    let f (x : A) := 2 • x
    have image := ih (s.image f) (by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨t,start,half⟩ := (hs x hx).2
      refine ⟨?_,fun i => 2 • t i,by simp [start,f],fun i => congrArg (2 • ·) (half i)⟩
      simpa [f,←mul_smul,←pow_succ] using (hs x hx).1)
    rw [pow_succ']
    apply (Finset.card_le_mul_card_image s 2 ?_).trans (Nat.mul_le_mul_left 2 image)
    intro b hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
    let fiber := s.filter (fun x => f x = f z)
    let shift : A ↪ A := ⟨fun x => x-z,fun _ _ h => sub_left_inj.mp h⟩
    have bound := small (fiber.map shift) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨mem,same⟩ := Finset.mem_filter.mp hx
      obtain ⟨t,st,ht⟩ := (hs x mem).2
      obtain ⟨u,su,hu⟩ := (hs z hz).2
      change 2 • (x-z) = 0 ∧ _
      refine ⟨by rw [smul_sub]; exact sub_eq_zero.mpr same,fun i => t i-u i,by change t 0-u 0=x-z; rw [st,su],?_⟩
      intro i; rw [smul_sub,ht,hu])
    simpa [fiber] using bound

theorem cubic_growth_at_two (E : Affine ℚ)
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [normal : L.fixingSubgroup.Normal]
    [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (M : Type) [Field M] [NumberField M] [Algebra L M] [FiniteDimensional L M]
    (k m : ℕ) (odd : ¬ 2 ∣ m) (extDegree : Module.finrank L M = m*2^k)
    (S : ℕ → (E.baseChange L).tateShafarevich) (nz : S 0 ≠ 0) (two : 2 • S 0 = 0)
    (step : ∀ i, S i = 2 • S (i+1)) :
    (∃ R : ℕ → E.tateShafarevich, R 0 ≠ 0 ∧ 2 • R 0 = 0 ∧ ∀ i, R i = 2 • R (i+1)) ∨
    ∃ C : Finset ((E.baseChange L).baseChange M).tateShafarevich, 2 < C.card ∧
      ∀ x ∈ C, 2 • x = 0 ∧ ∃ t : ℕ → _, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n := by
  classical
  obtain rational | growth := cubic_growth_with_coherent_lifts E L degree M k m odd extDegree S nz two step
  · exact Or.inl rational
  right
  by_contra no
  obtain ⟨e⟩ := growth k
  let f := e.trans (Function.Embedding.subtype _)
  let C := Finset.univ.map f
  have bound := layer_bound (A := ((E.baseChange L).baseChange M).tateShafarevich)
    (fun s hs => le_of_not_gt (fun big => no ⟨s,big,hs⟩)) (k+1+k) C (by
      intro x hx
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      exact ⟨by rw [pow_add]; exact (e u).property.1,(e u).property.2⟩)
  simp only [C,Finset.card_map,Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at bound
  rw [show (2 : ℕ)^(k+1+k) = 2^(k+1)*2^k from pow_add ..] at bound
  have lt : 2^k < 2^(k+1) := by rw [pow_succ]; have := Nat.two_pow_pos k; omega
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos _))

end DyadicDescent
#print axioms DyadicDescent.cubic_growth_at_two

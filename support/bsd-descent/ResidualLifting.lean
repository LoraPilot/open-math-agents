import ResidualImage

/-! A Galois-stable subgroup containing one point of exact dyadic order
contains the whole layer when the residual action is transitive. -/

namespace DyadicDescent
open WeierstrassCurve
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem full_layer_of_primitive (E : Affine ℚ)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T) (n : ℕ)
    (H : AddSubgroup (X E)) (stable : ∀ g : G, ∀ P ∈ H, (X E).ρ g P ∈ H)
    (P : X E) (mem : P ∈ H) (top : (2^(n+1) : ℕ) • P=0) (prim : (2^n : ℕ) • P≠0) :
    ∀ T : X E, (2^(n+1) : ℕ) • T=0 → T ∈ H := by
  induction n generalizing H P with
  | zero =>
    intro T ht
    by_cases z : T=0
    · exact z ▸ H.zero_mem
    obtain ⟨g,hg⟩ := trans P T top (by simpa using prim) ht z
    exact hg ▸ stable g _ mem
  | succ n ih =>
    have two (T : X E) (ht : (2 : ℕ) • T=0) : T ∈ H := by
      by_cases z : T=0
      · exact z ▸ H.zero_mem
      have killed : (2 : ℕ) • ((2^(n+1) : ℕ) • P)=0 := by rw [← mul_smul,← pow_succ',top]
      obtain ⟨g,hg⟩ := trans _ _ killed prim ht z
      exact hg ▸ stable g _ (H.nsmul_mem mem _)
    let dbl := nsmulAddMonoidHom (α := X E) 2
    let D := H.map dbl
    have st (g : G) : ∀ Q ∈ D, (X E).ρ g Q ∈ D := by
      rintro _ ⟨R,hR,rfl⟩
      exact ⟨_,stable g _ hR,(map_nsmul _ _ _).symm⟩
    have m : dbl P ∈ D := ⟨P,mem,rfl⟩
    have k : (2^(n+1) : ℕ) • dbl P=0 := by
      change (2^(n+1) : ℕ) • (2 • P)=0
      rwa [← mul_smul,← pow_succ]
    have nz : (2^n : ℕ) • dbl P≠0 := by
      change (2^n : ℕ) • (2 • P)≠0
      rwa [← mul_smul,← pow_succ]
    intro T ht
    have t : (2^(n+1) : ℕ) • (2 • T)=0 := by rwa [← mul_smul,← pow_succ]
    have hD := ih D st (dbl P) m k nz
    obtain ⟨R,hR,e⟩ := hD _ t
    have diff : (2 : ℕ) • (T-R)=0 := by rw [nsmul_sub,sub_eq_zero]; exact e.symm
    simpa using H.add_mem (two _ diff) hR

/-- Over a normal extension trivializing the coefficient group, a single
primitive restriction value forces every point of its layer to occur. -/
theorem full_layer_on_restriction (E : Affine ℚ) (K : Subgroup G) [K.Normal]
    (c : G → X E) (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (fixed : ∀ k ∈ K, ∀ g, (X E).ρ k (c g)=c g)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T)
    (n r : ℕ) (s : G) (hs : s ∈ K)
    (top : (2^(n+1+r) : ℕ) • c s=0) (prim : (2^n : ℕ) • c s≠0) :
    ∀ T : X E, (2^(n+1) : ℕ) • T=0 → ∃ k ∈ K, c k=T := by
  let f : K →* Multiplicative (X E) := {
    toFun := fun k => Multiplicative.ofAdd (c k)
    map_one' := by
      change c 1=0
      have eq := mul 1 1
      rw [one_mul,fixed _ K.one_mem] at eq
      exact add_eq_left.mp eq.symm
    map_mul' := by
      rintro ⟨k,hk⟩ ⟨l,_⟩
      change c (k*l)=c k+c l
      rw [mul,fixed _ hk] }
  let H : AddSubgroup (X E) := f.range.toAddSubgroup
  have st (g : G) (P : X E) (hp : P ∈ H) : (X E).ρ g P ∈ H := by
    obtain ⟨⟨k,hk⟩,rfl⟩ := hp
    let j := g*k*g⁻¹
    have hj : j ∈ K := Subgroup.Normal.conj_mem inferInstance k hk g
    refine ⟨⟨j,hj⟩,?_⟩
    change c j=(X E).ρ g (c k)
    have eq := congrArg c (show j*g=g*k by simp [j])
    rw [mul j g,mul g k,fixed j hj] at eq
    exact add_right_cancel (eq.trans (add_comm _ _))
  have trim (i : ℕ) (P : X E) (hp : P ∈ H) (ht : (2^(n+1+i) : ℕ) • P=0)
      (nz : (2^n : ℕ) • P≠0) : ∃ R ∈ H, (2^(n+1) : ℕ) • R=0 ∧ (2^n : ℕ) • R≠0 := by
    induction i generalizing P with
    | zero => exact ⟨P,hp,ht,nz⟩
    | succ i ih =>
      by_cases q : (2^(n+1) : ℕ) • P=0
      · exact ⟨P,hp,q,nz⟩
      · exact ih (2 • P) (H.nsmul_mem hp _) (by rwa [← mul_smul,← pow_succ])
          (by rwa [← mul_smul,← pow_succ])
  obtain ⟨R,hR,htR,nz⟩ := trim r (c s) ⟨⟨s,hs⟩,rfl⟩ top prim
  intro T ht
  obtain ⟨⟨k,hk⟩,eq⟩ := full_layer_of_primitive E trans n H st R hR htR nz T ht
  exact ⟨k,hk,eq⟩

end DyadicDescent
#print axioms DyadicDescent.full_layer_of_primitive
#print axioms DyadicDescent.full_layer_on_restriction

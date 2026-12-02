import CubicTraceTower
import Mathlib.Data.Fintype.Prod

namespace DyadicDescent

/-- Each pair of residues gives a distinct class killed by the level order. -/
theorem cubic_tower_coherent_embedding {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (period : ∀ x, σ (σ (σ x)) = x) (S : ℕ → A) (nz : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i)
    (tr : S 0 + σ (S 0) + σ (σ (S 0)) = 0) (i : ℕ) :
    let d := 2^(i+1)
    Nonempty ((Fin d × Fin d) ↪ {x : A // d • x = 0 ∧ ∃ t : ℕ → A, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n}) := by
  intro d
  let X := S i
  let Y := σ X
  have hx : d • X = 0 := by
    change (2^(i+1) : ℕ) • S i = 0
    rw [← TowerSplitting.level_order S nz two step i]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have hy : d • Y = 0 := (map_nsmul σ d X).symm.trans ((congrArg σ hx).trans σ.map_zero)
  let f (u : Fin d × Fin d) : {x : A // d • x = 0 ∧ ∃ t : ℕ → A, t 0 = x ∧ ∀ n, 2 • t (n+1) = t n} :=
    ⟨u.1.val • X + u.2.val • Y, by
      constructor
      · rw [smul_add,smul_comm d u.1.val,smul_comm d u.2.val,hx,hy,smul_zero,smul_zero,add_zero]
      · refine ⟨fun n => u.1.val • S (i+n) + u.2.val • σ (S (i+n)),by simp [X,Y],?_⟩
        intro n
        rw [smul_add,smul_comm 2 u.1.val,smul_comm 2 u.2.val,←map_nsmul,←Nat.add_assoc,step]
        ⟩
  refine ⟨⟨f,fun u v h => ?_⟩⟩
  have eq : u.1.val • X + u.2.val • Y = v.1.val • X + v.2.val • Y := congrArg Subtype.val h
  have cancel (x : A) (h : d • x = 0) (t : Fin d) : t.val • x + (d-t.val) • x = 0 := by
    rw [←add_smul, Nat.add_sub_of_le t.isLt.le,h]
  have rel : (u.1.val+(d-v.1.val)) • X + (u.2.val+(d-v.2.val)) • Y = 0 := by
    rw [add_smul,add_smul,add_add_add_comm,eq,add_add_add_comm,cancel X hx,cancel Y hy,add_zero]
  obtain ⟨a,b⟩ := cubic_trace_tower_relation σ period S nz two step tr i _ _ rel
  have coord (s t : Fin d) (dvd : d ∣ s.val+(d-t.val)) : s = t := by
    have hs := s.isLt
    have ht := t.isLt
    have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : s.val+(d-t.val) ≠ 0) dvd (by omega)
    exact Fin.ext (by omega)
  exact Prod.ext (coord _ _ a) (coord _ _ b)

theorem cubic_tower_deep_embedding {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (period : ∀ x, σ (σ (σ x)) = x) (S : ℕ → A) (nz : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i)
    (tr : S 0 + σ (S 0) + σ (σ (S 0)) = 0) (i : ℕ) :
    let d := 2^(i+1)
    Nonempty ((Fin d × Fin d) ↪ {x : A // d • x = 0 ∧ ∀ k : ℕ, ∃ y : A, (2^k : ℕ) • y = x}) := by
  intro d
  obtain ⟨e⟩ := cubic_tower_coherent_embedding σ period S nz two step tr i
  refine ⟨⟨fun u => ⟨(e u).val,(e u).property.1,?_⟩,?_⟩⟩
  · obtain ⟨t,start,half⟩ := (e u).property.2
    intro k
    refine ⟨t k,?_⟩
    induction k with
    | zero => simpa using start
    | succ k ih => rw [pow_succ,mul_smul,half,ih]
  · intro u v eq
    exact e.injective (Subtype.ext (congrArg (fun z : {x : A // d • x = 0 ∧ ∀ k : ℕ, ∃ y : A, (2^k : ℕ) • y = x} => z.val) eq))

theorem cubic_tower_level_embedding {A : Type*} [AddCommGroup A] (σ : A →+ A)
    (period : ∀ x, σ (σ (σ x)) = x) (S : ℕ → A) (nz : S 0 ≠ 0)
    (two : 2 • S 0 = 0) (step : ∀ i, 2 • S (i+1) = S i)
    (tr : S 0 + σ (S 0) + σ (σ (S 0)) = 0) (i : ℕ) :
    let d := 2^(i+1)
    Nonempty ((Fin d × Fin d) ↪ {x : A // d • x = 0}) := by
  intro d
  obtain ⟨e⟩ := cubic_tower_deep_embedding σ period S nz two step tr i
  exact ⟨e.trans ⟨fun x => ⟨x.val,x.property.1⟩,fun _ _ h => Subtype.ext (congrArg (fun z : {x : A // d • x = 0} => z.val) h)⟩⟩

end DyadicDescent
#print axioms DyadicDescent.cubic_tower_level_embedding

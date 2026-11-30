import RegisteredKummerSurvival
import KummerCentralizer
import Mathlib.GroupTheory.Index

/-! Recover both transvections at a common bounded depth from the index of the torsion representation. -/

namespace DyadicDescent
private abbrev Plane (n : ℕ) := ZMod n × ZMod n

private def shear (n : ℕ) : (Plane n ≃ₗ[ZMod n] Plane n) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; abel
  map_smul' a p := by ext <;> simp [mul_add,smul_eq_mul]

private def lowerShear (n : ℕ) : (Plane n ≃ₗ[ZMod n] Plane n) where
  toFun p := (p.1,p.2+p.1)
  invFun p := (p.1,p.2-p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; abel
  map_smul' a p := by ext <;> simp [mul_add,smul_eq_mul]

theorem transvections_of_image_index {G : Type*} [Group G] (n : ℕ)
    (ρ : G →* (Plane n ≃ₗ[ZMod n] Plane n)) (finite : ρ.range.index≠0) :
    ∃ t : ℕ, 0<t ∧ t≤ρ.range.index^2 ∧ ∃ u v : G,
      (∀ p : Plane n, ρ u p=(p.1+t*p.2,p.2)) ∧
      (∀ p : Plane n, ρ v p=(p.1,p.2+t*p.1)) := by
  obtain ⟨a,pa,ha,hu⟩ := ρ.range.exists_pow_mem_of_index_ne_zero finite (shear n)
  obtain ⟨b,pb,hb,hv⟩ := ρ.range.exists_pow_mem_of_index_ne_zero finite (lowerShear n)
  obtain ⟨u,eu⟩ := ρ.range.pow_mem hu b
  obtain ⟨v,ev⟩ := ρ.range.pow_mem hv a
  rw [← pow_mul] at eu ev
  refine ⟨a*b,Nat.mul_pos pa pb,by simpa [pow_two] using Nat.mul_le_mul ha hb,u,v,?_,?_⟩
  · rw [eu]
    generalize a*b=k
    intro p
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (((shear n ^ k) p).1+((shear n ^ k) p).2,((shear n ^ k) p).2)=_
      rw [ih]; simp [Nat.cast_succ,add_mul]; abel
  · rw [ev,Nat.mul_comm b a]
    generalize a*b=k
    intro p
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (((lowerShear n ^ k) p).1,((lowerShear n ^ k) p).2+((lowerShear n ^ k) p).1)=_
      rw [ih]; simp [Nat.cast_succ,add_mul]; abel

open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation
private abbrev V (j : ℕ) := Plane (2^(j+4))

theorem survival_of_image_indices (E : Affine ℚ) (scalar : HasScalar17 E)
    (s : ℕ → E.tateShafarevich) (nz : s 0≠0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) (j B : ℕ)
    (z : cocycles (X E) 1) (rep : π _ 1 z=(s (j+3)).val)
    (tors : ∀ g, (2^(j+4) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(j+4) : ℕ) • Q i)=(2^(j+4) : ℕ) • Q i)
    (basisMap : V j →+ X E) (inj : Function.Injective basisMap)
    (H : AddSubgroup (ι → V j))
    (F : Additive (torsionLevelKernel E (j+4)) →+ H) (onto : Function.Surjective F)
    (c : Additive (torsionLevelKernel E (j+4)) →+ V j)
    (hc : ∀ k, basisMap (c k)=DescentPrincipal.inhom _ z k.toMul.val)
    (hF : ∀ k i, basisMap ((F k).val i)=(X E).ρ k.toMul.val (Q i)-Q i)
    (ρ : G →* (V j ≃ₗ[ZMod (2^(j+4))] V j))
    (action : ∀ g p, (X E).ρ g (basisMap p)=basisMap (ρ g p))
    (finite : ρ.range.index≠0) (joint : H.index≠0) (pos : 0<B)
    (small : ρ.range.index^2*H.index*B < 2^j) :
    ∃ k : torsionLevelKernel E (j+4), (∀ i, (X E).ρ k.val (Q i)=Q i) ∧
      B • DescentPrincipal.inhom _ z k.val≠0 := by
  obtain ⟨t,pt,ht,u,v,hu,hv⟩ := transvections_of_image_index _ ρ finite
  apply survival_of_galois_transvections E scalar s nz bot step j t H.index B z rep tors Q rat
    basisMap inj H H.nsmul_index_mem F onto c hc hF u v
    (fun p => (action u p).trans (congrArg basisMap (hu p)))
    (fun p => (action v p).trans (congrArg basisMap (hv p)))
  intro dvd
  have lower := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos pt (Nat.pos_of_ne_zero joint)) pos) dvd
  exact (not_lt_of_ge lower) (lt_of_le_of_lt (Nat.mul_le_mul_right B (Nat.mul_le_mul_right H.index ht)) small)

end DyadicDescent
#print axioms DyadicDescent.survival_of_image_indices

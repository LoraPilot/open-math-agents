import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

namespace QuadraticCharacter
open scoped Classical

-- Index-two Galois descent, using the fixed-field argument in @carterleffen's Sha[2] proof.
theorem realize {K L A : Type*} [Field K] [Field L] [CharZero L] [Algebra K L] [IsGalois K L]
    [AddCommGroup A] (T : A) (hT : T+T=0) (f : (L ≃ₐ[K] L) → A)
    (mul : ∀ g h, f (g*h)=f g+f h) (values : ∀ g, f g=0 ∨ f g=T)
    (closed : IsClosed {g | f g=0}) :
    ∃ r : K, ∃ t : L, r ≠ 0 ∧ t^2=algebraMap K L r ∧
      ∀ g : L ≃ₐ[K] L, f g = if g t=t then 0 else T := by
  by_cases trivial : ∀ g, f g=0
  · exact ⟨1,1,one_ne_zero,by simp,fun g => by simp [trivial]⟩
  obtain ⟨s,hs⟩ := not_forall.mp trivial
  have one : f 1=0 := by have h := mul 1 1; simp only [one_mul] at h; exact (add_eq_left.mp h.symm)
  have inv (g) : f g⁻¹= -f g := eq_neg_of_add_eq_zero_left (by rw [←mul,inv_mul_cancel,one])
  let H : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {g | f g=0}
      one_mem' := one
      mul_mem' := fun {g h} hg hh => (mul g h).trans (by rw [hg,hh,add_zero])
      inv_mem' := fun {g} hg => (inv g).trans (by rw [hg,neg_zero]) }
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,closed⟩ : ClosedSubgroup (L ≃ₐ[K] L))
  have out : s ∉ (IntermediateField.fixedField H).fixingSubgroup := by rw [e]; exact hs
  rw [IntermediateField.mem_fixingSubgroup_iff] at out
  push Not at out
  obtain ⟨x,hx,hne⟩ := out
  rw [IntermediateField.mem_fixedField_iff] at hx
  let t := x-s x
  have nt : t ≠ 0 := sub_ne_zero.mpr hne.symm
  have fs := (values s).resolve_left hs
  have ss : s (s x)=x := hx (s*s) (by change f (s*s)=0; rw [mul,fs,hT])
  have st : s t= -t := by simp [t,ss]
  have fix (g) (h : f g=0) : g t=t := by
    have mem : s⁻¹*g*s ∈ H := by change f _=0; rw [mul,mul,inv,h,add_zero,neg_add_cancel]
    have h2 := congrArg s (hx _ mem)
    have h3 : g (s x)=s x := by simpa [mul_assoc] using h2
    exact (map_sub g x (s x)).trans (by rw [hx g h,h3])
  have flip (g) (h : f g ≠ 0) : g t= -t := by
    have h2 := congrArg s (fix (s⁻¹*g) (by rw [mul,inv,fs,(values g).resolve_left h,neg_add_cancel]))
    simpa [st] using h2
  have range := (InfiniteGalois.mem_range_algebraMap_iff_fixed (K := L) (k := K) (t^2)).mpr
    (fun g => by by_cases h : f g=0 <;> simp [map_pow,fix,flip,h])
  obtain ⟨r,hr⟩ := range
  refine ⟨r,t,fun h => (pow_ne_zero 2 nt) (by rw [←hr,h,map_zero]),hr.symm,?_⟩
  intro g
  by_cases h : f g=0
  · simp [fix g h,h]
  · rw [if_neg (by rw [flip g h]; exact neg_ne_self.mpr nt)]
    exact (values g).resolve_left h

/-- A square root defines a continuous character valued in any chosen
point killed by two. This constructs the character in the reverse direction. -/
theorem of_root {K L A : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    [Algebra.IsIntegral K L] [AddCommGroup A] [TopologicalSpace A]
    (r : K) (t : L) (ht : t^2=algebraMap K L r) (nt : t ≠ 0) (T : A) (two : T+T=0) :
    let f := fun g : L ≃ₐ[K] L => if g t=t then (0 : A) else T
    Continuous f ∧ ∀ g h, f (g*h)=f g+f h := by
  intro f
  have sign (g : L ≃ₐ[K] L) : g t=t ∨ g t= -t := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,ht,g.commutes]
  constructor
  · let H := MulAction.stabilizer (L ≃ₐ[K] L) t
    have op : IsOpen (H : Set (L ≃ₐ[K] L)) := stabilizer_isOpen_of_isIntegral t
    have cl := H.isClosed_of_isOpen op
    apply continuous_def.mpr
    intro U _
    by_cases z : (0 : A) ∈ U <;> by_cases v : T ∈ U
    · have eq : f ⁻¹' U = Set.univ := by ext g; simp [f]; split <;> simp_all
      rw [eq]; exact isOpen_univ
    · have eq : f ⁻¹' U = (H : Set _) := by ext g; change (if g t=t then 0 else T) ∈ U ↔ g t=t; split <;> simp_all
      rwa [eq]
    · have eq : f ⁻¹' U = (H : Set _)ᶜ := by ext g; change (if g t=t then 0 else T) ∈ U ↔ ¬ g t=t; split <;> simp_all
      rw [eq]; exact cl.isOpen_compl
    · have eq : f ⁻¹' U = ∅ := by ext g; simp [f]; split <;> simp_all
      rw [eq]; exact isOpen_empty
  · intro g h
    rcases sign g with hg|hg <;> rcases sign h with hh|hh <;>
      simp [f,AlgEquiv.mul_apply,hg,hh,neg_ne_self.mpr nt,two]

/-- Multiplying square roots adds their kernel-valued characters pointwise. -/
theorem of_root_mul {K L A : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    [AddCommGroup A] (r s : K) (t u : L) (ht : t^2=algebraMap K L r)
    (hu : u^2=algebraMap K L s) (nt : t ≠ 0) (nu : u ≠ 0)
    (T : A) (two : T+T=0) (g : L ≃ₐ[K] L) :
    (if g (t*u)=t*u then 0 else T) =
      (if g t=t then 0 else T)+(if g u=u then 0 else T) := by
  have sign (x : L) (d : K) (h : x^2=algebraMap K L d) : g x=x ∨ g x= -x := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,h,g.commutes]
  rcases sign t r ht with h|h <;> rcases sign u s hu with k|k <;>
    simp [map_mul,h,k,neg_ne_self.mpr nt,neg_ne_self.mpr nu,neg_ne_self.mpr (mul_ne_zero nt nu),two]

end QuadraticCharacter
#print axioms QuadraticCharacter.realize
#print axioms QuadraticCharacter.of_root
#print axioms QuadraticCharacter.of_root_mul

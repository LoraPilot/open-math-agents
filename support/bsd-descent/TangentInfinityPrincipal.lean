import TangentGaloisCochain
import TangentLocalPreimage
namespace DyadicDescent
open scoped Classical

/-- At a split place, a label b times a local square gives the coboundary of U. -/
theorem tangent_split_complement_coboundary {K L A : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup A] (g : L ≃ₐ[K] L) (ρ : A →+ A) (T U : A)
    (t m B v q : L) (nt : g t=t) (nq : q ≠ 0) (nB : B ≠ 0) (fix : g q=q)
    (square : v^2=(B*q)^2) (act : ρ U=U+(if radicalMinus (g B/B) then T else 0)) :
    tangentGaloisCochain t m B v T U g=ρ U-U := by
  have s : g v/v=g B/B := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq <;>
      rw [eq] <;> simp [map_mul,fix] <;> field_simp
  simp [tangentGaloisCochain,nt,tangentActionSign,s,act,add_comm U]

/-- The other split label is already a square in the local field. -/
theorem tangent_split_square_coboundary {K L A : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup A] (g : L ≃ₐ[K] L) (T U : A)
    (t m B v q : L) (nt : g t=t) (nq : q ≠ 0) (fix : g q=q) (square : v^2=q^2) :
    tangentGaloisCochain t m B v T U g=0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq|eq <;>
    norm_num [tangentGaloisCochain,nt,tangentActionSign,eq,fix,nq,radicalMinus]
/-- The same local point witnesses the coboundary for every Galois automorphism at an infinite quartic point. -/
theorem tangent_infinity_principal {K L A : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] [AddCommGroup A] (ρ : (L ≃ₐ[K] L) → A →+ A) (T U : A)
    (b r X Y Z u w c s : K) (t B v : L) (nr : r ≠ 0) (nu : u ≠ 0)
    (ny : Y ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nv : v ≠ 0)
    (base : X^2=4*b*Y^2+r*Z^2) (pt : w^2=r*u^4)
    (ev : conicPolar b r X Y Z (r*u^2) 0 w=c*s^2)
    (tr : t^2=algebraMap K L r) (Br : B^2=algebraMap K L b)
    (vr : v^2=algebraMap K L b*(algebraMap K L X+t*algebraMap K L Z)*algebraMap K L c)
    (action : ∀ g : L ≃ₐ[K] L, ρ g U=U+(if radicalMinus (g B/B) then T else 0)) :
    ∃ Q : A, ∀ g : L ≃ₐ[K] L, tangentGaloisCochain t (algebraMap K L (2*b*Y*c)) B v T U g=ρ g Q-Q := by
  let j := algebraMap K L
  obtain ⟨t₀,root,_⟩ := local_tangent_infinity_square b r X Y Z u w c s nr nu ny nb base pt ev
  have ts : t^2=(j t₀)^2 := by rw [←map_pow,root]; exact tr
  have desc : ∃ q : K, j q=t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ts with pos|neg
    · exact ⟨t₀,pos.symm⟩
    · exact ⟨-t₀,by rw [map_neg,neg]⟩
  obtain ⟨q,hq⟩ := desc
  have qr : q^2=r := j.injective (by rw [map_pow,hq]; exact tr)
  have fixed (g : L ≃ₐ[K] L) : g t=t := hq ▸ g.commutes q
  have vd : v^2=j (b*(X+q*Z)*c) := by simpa only [map_mul,map_add,hq] using vr
  have nB : B ≠ 0 := fun h => nb (j.injective (by simpa [h] using Br.symm))
  rcases infinity_label_for_either_root b r X Y Z u w c s q nr nu ny nb nc base pt ev qr with ⟨d,hd⟩|⟨d,hd⟩
  · have eq : v^2=(j d)^2 := by rw [vd,hd,map_mul,pow_two]
    have nd : j d ≠ 0 := fun h => (pow_ne_zero 2 nv) (by simpa [h] using eq)
    refine ⟨0,fun g => ?_⟩
    simpa using tangent_split_square_coboundary g T U t _ B v (j d) (fixed g) nd (g.commutes _) eq
  · have eq : v^2=(B*j d)^2 := by rw [vd,hd,map_mul,map_pow,mul_pow,Br]
    have nd : j d ≠ 0 := fun h => (pow_ne_zero 2 nv) (by simpa [h] using eq)
    exact ⟨U,fun g => tangent_split_complement_coboundary g (ρ g) T U t _ B v (j d)
      (fixed g) nd nB (g.commutes _) eq (action g)⟩

end DyadicDescent
#print axioms DyadicDescent.tangent_infinity_principal

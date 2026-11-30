import TangentRadical
import TangentContinuity

namespace DyadicDescent
open scoped Classical

/-- The cochain on the Krull Galois group obtained from the two radical signs. -/
noncomputable def tangentGaloisCochain {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup A] (t m B v : L) (T U : A) (g : L ≃ₐ[K] L) : A :=
  let i := decide (g t ≠ t)
  (if radicalMinus (tangentActionSign g.toRingEquiv m B v i) then T else 0)+(if i then U else 0)

theorem tangentGaloisCochain_continuous {K L A : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] [AddCommGroup A] [TopologicalSpace A] (t m B v : L) (T U : A) :
    Continuous (tangentGaloisCochain (K := K) t m B v T U) := by
  apply continuous_of_two_radicals t v
  intro g h ht hv
  simp [tangentGaloisCochain,tangentActionSign,ht,hv]

/-- The norm equation for the label supplies the inhomogeneous cocycle relation. -/
theorem tangentGaloisCochain_mul {K L A : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    [AddCommGroup A] (ρ : (L ≃ₐ[K] L) → A →+ A) (T U : A) (twoT : T+T=0) (twoU : U+U=0)
    (r b X Y Z c : K) (t B v : L) (nt : t ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (tr : t^2=algebraMap K L r) (Br : B^2=algebraMap K L b)
    (vr : v^2=algebraMap K L b*(algebraMap K L X+t*algebraMap K L Z)*algebraMap K L c)
    (base : X^2=4*b*Y^2+r*Z^2) (nm : 2*b*Y*c ≠ 0)
    (gt : ∀ g, ρ g T=T) (gu : ∀ g, ρ g U=U+(if radicalMinus (g B/B) then T else 0))
    (g h : L ≃ₐ[K] L) :
    let f := tangentGaloisCochain t (algebraMap K L (2*b*Y*c)) B v T U
    f (g*h)=f g+ρ g (f h) := by
  let j := algebraMap K L
  let m := j (2*b*Y*c)
  let sw := fun k : L ≃ₐ[K] L => decide (k t ≠ t)
  have signs (k : L ≃ₐ[K] L) : k t=t ∨ k t= -t := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,tr,k.commutes]
  have mulsw : sw (g*h)=xor (sw g) (sw h) := by
    rcases signs g with a|a <;> rcases signs h with d|d <;>
      simp [sw,AlgEquiv.mul_apply,a,d,neg_ne_self.mpr nt]
  have radical (k : L ≃ₐ[K] L) :
      if sw k then v^2*k.toRingEquiv (v^2)=B^2*m^2 else k.toRingEquiv (v^2)=v^2 := by
    rcases signs k with fix|flip
    · simp [sw,fix,vr,k.commutes]
    · simp only [sw,flip,neg_ne_self.mpr nt,ne_eq,not_false_eq_true,decide_true,if_true]
      rw [vr,Br]
      change (j b*(j X+t*j Z)*j c)*k (j b*(j X+t*j Z)*j c)=j b*m^2
      simpa [m,j,map_ofNat] using split_tangent_label_norm k.toRingEquiv (j b) t (j X) (j Y)
        (j Z) (j c) (k.commutes b) flip (k.commutes X) (k.commutes Z) (k.commutes c)
        (by simpa [j,map_ofNat,tr] using congrArg j base)
  have eq := tangent_radical_point_cocycle g.toRingEquiv h.toRingEquiv (ρ g) T U twoT twoU
    m B v (sw g) (sw h) ((map_ne_zero j).mpr nm) nB nv (g.commutes _) (by rw [Br]; exact g.commutes _)
    (gt g) (gu g) (radical g) (radical h)
  change (if radicalMinus (tangentActionSign _ m B v (sw (g*h))) then T else 0)+
    (if sw (g*h) then U else 0)=_
  rw [mulsw]
  exact eq
end DyadicDescent
#print axioms DyadicDescent.tangentGaloisCochain_continuous
#print axioms DyadicDescent.tangentGaloisCochain_mul

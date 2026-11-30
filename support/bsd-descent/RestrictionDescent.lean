import RegistryDescent
import LocalCoboundary
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace IsogenyFiber
open scoped Classical
open WeierstrassCurve.Affine ContinuousCohomology CategoryTheory

-- From @carterleffen's merged Sha[2] proof, absoluteGaloisGroup_map_spec.
private theorem restriction_embedding {K V : Type} [Field K] [Field V] (f : K →+* V) :
    ∃ j : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, j (algebraMap K _ r) = algebraMap V _ (f r)) ∧
      ∀ (g : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        j ((Field.absoluteGaloisGroup.map f g).toAlgHom x) = g.toAlgHom (j x) := by
  let _ : Algebra K V := f.toAlgebra
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := j.toAlgebra
  refine ⟨j,fun r => j.commutes r,fun g x => ?_⟩
  exact AlgEquiv.restrictNormal_commutes (g.restrictScalars K) (AlgebraicClosure K) x

theorem local_quartic_of_restriction (V : Type) [Field V] [CharZero V] (f : ℚ →+* V)
    (b : ℤ) (r : ℚ) (hr : r ≠ 0) (t : AlgebraicClosure ℚ) (ht : t^2=(r : AlgebraicClosure ℚ))
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT)
    (res : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map f)
      (𝟙 _) 1).hom (π _ 1 z) = 0) : TwistCertificate.RationalPoint V b r := by
  let E := curve (-(b : ℚ)/4)
  let F := AlgebraicClosure V
  let φ := Field.absoluteGaloisGroup.map f
  obtain ⟨(P : (E.baseChange (AlgebraicClosure ℚ)).Point),hP⟩ := DescentPrincipal.inhom_of_map_eq_zero φ z res
  obtain ⟨j0,_,comm⟩ := restriction_embedding f
  let j : AlgebraicClosure ℚ →ₐ[ℚ] F := j0.toRatAlgHom
  have eqm (g : F ≃ₐ[V] F) : j.comp (φ g).toAlgHom =
      (g.restrictScalars ℚ).toAlgHom.comp j := AlgHom.ext (comm g)
  have base : E.baseChange F = curve (algebraMap V F (-(b : V)/4)) := by
    ext <;> simp [E,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  let T : (E.baseChange F).Nonsingular 0 0 := by
    rw [← j.map_zero]; exact (E.baseChange_nonsingular j.injective ..).mpr hT
  have tt : (j t)^2=algebraMap V F (r : V) := by rw [←map_pow,ht]; simp
  have nt : j t ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at tt; exact (map_ne_zero (algebraMap V F)).mpr (by exact_mod_cast hr) tt.symm
  have H (g : F ≃ₐ[V] F) :
      Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom (Point.map (W' := E) j P) -
      Point.map (W' := E) j P = if g (j t)=j t then 0 else Point.some 0 0 T := by
    have h := congrArg (Point.map (W' := E) j) ((hP g).symm.trans (hz (φ g)))
    change Point.map j (Point.map (W' := E) (φ g).toAlgHom P - P) = _ at h
    rw [map_sub] at h
    have e1 : Point.map (W' := E) j (Point.map (W' := E) (φ g).toAlgHom P) = Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom (Point.map (W' := E) j P) := by
      erw [Point.map_map,Point.map_map,eqm g]; rfl
    rw [e1] at h
    have equiv : (φ g).toAlgHom t=t ↔ g (j t)=j t := by
      have c : j ((φ g).toAlgHom t) = g (j t) := comm g t
      rw [← c]; exact j.injective.eq_iff.symm
    split_ifs at h ⊢ <;> simp_all [Point.map_some]
  obtain ⟨u,v,w,n,h⟩ := point_of_coboundary (-(b : V)/4) (r : V) (j t) nt tt
    (E.baseChange F) base (fun g => Point.map (W' := E) (g.restrictScalars ℚ).toAlgHom)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) T (Point.map j P) H
  exact ⟨u,v,w,n,by rwa [show -4*(-(b : V)/4) = b by ring] at h⟩

private theorem transport_quartic {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F]
    (f : K →+* F) {b : ℤ} {r : ℚ} (H : TwistCertificate.RationalPoint K b r) :
    TwistCertificate.RationalPoint F b r := by
  obtain ⟨u,v,w,n,h⟩ := H
  exact ⟨f u,f v,f w,n.imp (map_ne_zero f).mpr (map_ne_zero f).mpr,
    by simpa [CongruentOne.cover] using congrArg f h⟩

open NumberField IsDedekindDomain in
set_option maxHeartbeats 1500000 in
theorem sha_quadratic_kernel_scaled_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (r : ℚ) (hr : r ≠ 0) (t : AlgebraicClosure ℚ) (ht : t^2=(r : AlgebraicClosure ℚ))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) : S = 0 := by
  apply sha_character_zero_scaled_of_certificate p hp b hb r hr t ht S z rep hT hz
  · let f := algebraMap ℚ Rat.infinitePlace.Completion
    let : CharZero Rat.infinitePlace.Completion := (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).charZero
    apply transport_quartic (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
    apply local_quartic_of_restriction _ f b r hr t ht z hT hz
    rw [rep]
    exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.property.1 Rat.infinitePlace
  · intro q hq
    let prime : Nat.Primes := ⟨q,hq.out⟩
    let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm prime
    let f := algebraMap ℚ (v.adicCompletion ℚ)
    let e : v.adicCompletion ℚ →+* ℚ_[q] := (Padic.adicCompletionEquiv (𝓞 ℚ) prime).symm.toRingHom
    let : CharZero (v.adicCompletion ℚ) := e.charZero
    apply transport_quartic e
    apply local_quartic_of_restriction _ f b r hr t ht z hT hz
    rw [rep]
    exact (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp S.property.2
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm prime)

theorem sha_quadratic_kernel_scaled (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (r : ℚ) (hr : r ≠ 0) (t : AlgebraicClosure ℚ) (ht : t^2=(r : AlgebraicClosure ℚ))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) : S = 0 := by
  exact sha_quadratic_kernel_scaled_of_certificate p (Or.inl hp) b hb r hr t ht S z rep hT hz

theorem sha_quadratic_kernel (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (r : ℚ) (hr : r ≠ 0) (t : AlgebraicClosure ℚ) (ht : t^2=(r : AlgebraicClosure ℚ))
    (S : (curve (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (curve (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((curve (-(b : ℚ)/4)).baseChange (AlgebraicClosure ℚ)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) : S = 0 :=
  sha_quadratic_kernel_scaled p hp b (Or.inl hb) r hr t ht S z rep hT hz

end IsogenyFiber
#print axioms IsogenyFiber.local_quartic_of_restriction

#print axioms IsogenyFiber.sha_quadratic_kernel

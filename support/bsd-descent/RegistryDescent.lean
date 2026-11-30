import QuarticCoboundary
import PrincipalCocycle
import RationalDescent

namespace IsogenyFiber

open scoped Classical
open WeierstrassCurve.Affine ContinuousCohomology

private abbrev W (a : ℚ) := curve a
private abbrev L := AlgebraicClosure ℚ

theorem registry_class_zero (a r : ℚ) (ha : a ≠ 0) (hr : r ≠ 0)
    (t : L) (ht : t^2 = (r : L))
    (z : cocycles (W a).galoisRepresentation 1)
    (hT : ((W a).baseChange L).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t = t then 0 else Point.some 0 0 hT)
    (u v w : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) (h : CongruentOne.cover (-4*a) r u v w) :
    π (W a).galoisRepresentation 1 z = 0 := by
  have hW : (W a).baseChange L = curve (a : L) := by
    ext <;> simp [W,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have fixed (σ : Field.absoluteGaloisGroup ℚ) (b : ℚ) : σ.toAlgHom (b : L) = b := by
    exact σ.toAlgHom.commutes b
  have sign (σ : Field.absoluteGaloisGroup ℚ) : σ.toAlgHom t = t ∨ σ.toAlgHom t = -t := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,ht,fixed]
  have H : CongruentOne.cover (-4*(a : L)) (t^2) (u : L) (v : L) (w : L) := by
    rw [ht]; unfold CongruentOne.cover at h ⊢; exact_mod_cast h
  have non : (u : L) ≠ 0 ∨ (v : L) ≠ 0 := by exact_mod_cast huv
  obtain ⟨_,P,hP⟩ := quartic_coboundary ((W a).baseChange L) (a : L) t u v w
    (by exact_mod_cast ha) (fun ht0 => hr (by exact_mod_cast (show (r : L) = 0 by rw [←ht,ht0]; simp)))
    hW non H (fun σ : Field.absoluteGaloisGroup ℚ => σ.toRingEquiv)
    (fun σ => Point.map (W' := W a) σ.toAlgHom) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun σ => ⟨fixed σ a,fixed σ u,fixed σ v,fixed σ w,sign σ⟩)
  apply DescentPrincipal.π_eq_zero_of_inhom z P
  intro σ
  rw [hz σ]
  exact (hP σ).symm

theorem sha_character_zero_scaled_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (r : ℚ) (hr : r ≠ 0) (t : L) (ht : t^2 = (r : L))
    (S : (W (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (W (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((W (-(b : ℚ)/4)).baseChange L).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t = t then 0 else Point.some 0 0 hT)
    (realPoint : TwistCertificate.RationalPoint ℝ b r)
    (finitePoints : ∀ (q : ℕ) [Fact q.Prime], TwistCertificate.RationalPoint ℚ_[q] b r) :
    S = 0 := by
  have rational : TwistCertificate.RationalPoint ℚ b r := by
    rcases hb with h | rfl
    · exact TwistCertificate.rational_descent_of_certificate p hp r hr b h realPoint finitePoints
    · apply (TwistCertificate.scale_sixteen _ _ _).mpr
      exact TwistCertificate.rational_descent_of_certificate p hp r hr _ (Or.inl rfl)
        ((TwistCertificate.scale_sixteen _ _ _).mp realPoint)
        (fun q _ => (TwistCertificate.scale_sixteen _ _ _).mp (finitePoints q))
  obtain ⟨u,v,w,huv,h⟩ := rational
  have pp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have bn : (b : ℚ) ≠ 0 := by rcases hb with (rfl|rfl)|rfl <;> simp [pp]
  apply Subtype.ext
  change S.val = 0
  rw [← rep]
  apply registry_class_zero _ _ (by exact div_ne_zero (neg_ne_zero.mpr bn) (by norm_num)) hr t ht z hT hz u v w huv
  rw [show -4 * (-(b : ℚ) / 4) = b by ring]; exact h

theorem sha_character_zero_scaled (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (r : ℚ) (hr : r ≠ 0) (t : L) (ht : t^2 = (r : L))
    (S : (W (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (W (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((W (-(b : ℚ)/4)).baseChange L).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t = t then 0 else Point.some 0 0 hT)
    (realPoint : TwistCertificate.RationalPoint ℝ b r)
    (finitePoints : ∀ (q : ℕ) [Fact q.Prime], TwistCertificate.RationalPoint ℚ_[q] b r) :
    S = 0 := by
  exact sha_character_zero_scaled_of_certificate p (Or.inl hp) b hb r hr t ht S z rep hT hz realPoint finitePoints

theorem sha_character_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (b : ℤ) (hb : b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2)
    (r : ℚ) (hr : r ≠ 0) (t : L) (ht : t^2 = (r : L))
    (S : (W (-(b : ℚ)/4)).tateShafarevich)
    (z : cocycles (W (-(b : ℚ)/4)).galoisRepresentation 1)
    (rep : π _ 1 z = S.val)
    (hT : ((W (-(b : ℚ)/4)).baseChange L).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup ℚ, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t = t then 0 else Point.some 0 0 hT)
    (realPoint : TwistCertificate.RationalPoint ℝ b r)
    (finitePoints : ∀ (q : ℕ) [Fact q.Prime], TwistCertificate.RationalPoint ℚ_[q] b r) :
    S = 0 :=
  sha_character_zero_scaled p hp b (Or.inl hb) r hr t ht S z rep hT hz realPoint finitePoints

end IsogenyFiber
#print axioms IsogenyFiber.registry_class_zero

#print axioms IsogenyFiber.sha_character_zero

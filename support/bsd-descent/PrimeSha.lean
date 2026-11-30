import DualKernel

namespace IsogenyFiber

open scoped Classical
open CategoryTheory TopRep ContinuousCohomology WeierstrassCurve.Affine

private abbrev G := Field.absoluteGaloisGroup ℚ
private abbrev C := AlgebraicClosure ℚ

set_option maxHeartbeats 1000000 in
private theorem quartic_kernel_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (b : ℤ) (hb : (b = -(p : ℤ)^2 ∨ b = 4*(p : ℤ)^2) ∨ b = 16*(-(p : ℤ)^2))
    (a : ℚ) (model : a = -(b : ℚ)/4) (ha : a ≠ 0) (F : WeierstrassCurve.Affine ℚ)
    (f : (curve a).galoisRepresentation ⟶ F.galoisRepresentation)
    (surj : Function.Surjective f.hom)
    (ker : ∀ Q, f.hom Q = 0 → Q=0 ∨ Q=Point.some 0 0 (native_origin_smooth a ha))
    (S : (curve a).tateShafarevich) (killed : shaMorphism f S = 0) : S = 0 := by
  subst a
  let X := (curve (-(b : ℚ)/4)).galoisRepresentation
  let Y := F.galoisRepresentation
  let i := ContinuousMonoidHom.id G
  have killedH : (ContinuousCohomology.map i f 1).hom S.val = 0 :=
    congrArg (fun U : F.tateShafarevich => U.val) killed
  obtain ⟨z,rep⟩ := DescentPrincipal.π_one_surjective X S.val
  have hz : π Y 1 (cocyclesMap i f 1 z) = 0 := by
    have h := ConcreteCategory.congr_hom (π_map i f 1) z
    change (ContinuousCohomology.map i f 1).hom (π X 1 z) = π Y 1 _ at h
    apply h.symm.trans
    rw [rep]
    exact killedH
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_π_eq_zero _ hz
  apply sha_isogeny_kernel_zero_scaled_of_certificate p hp b hb S z rep _ f.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom surj ker
    (fun g => Y.ρ g) (fun g P => ?_) ⟨Q,fun g => (inhom_map f z g).symm.trans (hQ g)⟩
  exact DFunLike.congr_fun (f.hom.isIntertwining' g) P

/-- The normalized dual on E_(4p²) has the quartic coefficient -16p²,
which becomes -p² by doubling the quartic's second coordinate. -/
theorem prime_dual_kernel_zero_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (a : ℚ) (model : a = -(p : ℚ)^2) (ha : a ≠ 0)
    (S : (curve (-4*a)).tateShafarevich) (h : shaMorphism (dualMorphism a ha) S = 0) : S=0 := by
  have hn : -4*a ≠ 0 := mul_ne_zero (by norm_num) ha
  apply quartic_kernel_of_certificate p hp (16*(-(p : ℤ)^2)) (Or.inr rfl) (-4*a) (by push_cast; rw [model]; ring) hn
    _ (dualMorphism a ha) (normalizedDual_surjective a ha)
    (fun Q => (normalizedDual_kernel a ha _ Q).mp) S h

theorem prime_dual_kernel_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (a : ℚ) (model : a = -(p : ℚ)^2) (ha : a ≠ 0)
    (S : (curve (-4*a)).tateShafarevich) (h : shaMorphism (dualMorphism a ha) S = 0) : S=0 := by
  exact prime_dual_kernel_zero_of_certificate p (Or.inl hp) a model ha S h

/-- The registered Tate–Shafarevich group of y²=x³-p²x has trivial two-torsion
for every prime p congruent to 3 modulo 8. -/
theorem prime_sha_two_zero_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p)
    (S : (curve (-(p : ℚ)^2)).tateShafarevich) (h : (2 : ℕ) • S = 0) : S=0 := by
  let a := -(p : ℚ)^2
  have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hf := prime_dual_kernel_zero_of_certificate p hp a rfl ha (shaMorphism (isogenyMorphism a ha) S)
    ((dual_comp_on_sha a ha S).trans h)
  apply quartic_kernel_of_certificate p hp (4*(p : ℤ)^2) (Or.inl (Or.inr rfl)) a (by dsimp [a]; push_cast; ring) ha
    _ (isogenyMorphism a ha) (geometric_surjective a ha) (fun Q => (geometric_kernel a ha _ Q).mp) S hf

theorem prime_sha_two_zero (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (S : (curve (-(p : ℚ)^2)).tateShafarevich) (h : (2 : ℕ) • S = 0) : S=0 := by
  exact prime_sha_two_zero_of_certificate p (Or.inl hp) S h

/-- On registered Sha the normalized dual and the second quartic isogeny
have the same kernel. Both kernels are trivial for this prime family. -/
theorem prime_sha_dual_kernel_eq (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3)
    (a : ℚ) (model : a = -(p : ℚ)^2) (ha : a ≠ 0) :
    (shaMorphism (dualMorphism a ha)).ker =
      (shaMorphism (isogenyMorphism (-4*a) (mul_ne_zero (by norm_num) ha))).ker := by
  have hn : -4*a ≠ 0 := mul_ne_zero (by norm_num) ha
  ext S
  constructor
  · intro h
    have hs := prime_dual_kernel_zero p hp a model ha S h
    simp [hs]
  · intro h
    have hs := quartic_kernel_of_certificate p (Or.inl hp) (16*(-(p : ℤ)^2)) (Or.inr rfl) (-4*a)
      (by push_cast; rw [model]; ring) hn _ (isogenyMorphism (-4*a) hn)
      (geometric_surjective _ hn) (fun Q => (geometric_kernel _ hn _ Q).mp) S h
    simp [hs]

theorem prime_sha_layer_card_of_certificate (p : ℕ) [Fact p.Prime] (hp : TwistCertificate.DescentPrime p) (n : ℕ) :
    Nat.card {S : (curve (-(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  have trivialLayer (S : (curve (-(p : ℚ)^2)).tateShafarevich) (h : (2^n : ℕ) • S = 0) : S=0 := by
    induction n generalizing S with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ (2 : ℕ) n,mul_smul] at h
      exact prime_sha_two_zero_of_certificate p hp S (ih _ h)
  apply Nat.card_eq_one_iff_unique.mpr
  exact ⟨⟨fun x y => Subtype.ext ((trivialLayer _ x.2).trans (trivialLayer _ y.2).symm)⟩,
    ⟨⟨0,smul_zero _⟩⟩⟩

theorem prime_sha_layer_card (p : ℕ) [Fact p.Prime] (hp : p % 8 = 3) (n : ℕ) :
    Nat.card {S : (curve (-(p : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  exact prime_sha_layer_card_of_certificate p (Or.inl hp) n

theorem seven_sha_layer_card (n : ℕ) :
    Nat.card {S : (curve (-(7 : ℚ)^2)).tateShafarevich // (2^n : ℕ) • S = 0} = 1 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact prime_sha_layer_card_of_certificate 7 (Or.inr ⟨by decide,TwistCertificate.seven_dual_two⟩) n

end IsogenyFiber
#print axioms IsogenyFiber.prime_dual_kernel_zero
#print axioms IsogenyFiber.prime_sha_two_zero
#print axioms IsogenyFiber.prime_sha_dual_kernel_eq
#print axioms IsogenyFiber.prime_sha_layer_card

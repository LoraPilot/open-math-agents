import ZeroJSixForward
import RationalDescent
import RestrictionDescent

/-! Vanishing of rational Sha[2] on the pointed zero-j curve at parameter six. -/
namespace DyadicDescent
open NumberField IsDedekindDomain

private theorem rat_quartic_map {V W : Type} [Field V] [Algebra ℚ V] [Field W] [Algebra ℚ W]
    (f : V →+* W) (a b r : ℚ) (point : LocallySolubleQuartic V a b r) :
    LocallySolubleQuartic W a b r := by
  obtain ⟨u,v,w,h,eq⟩ := point
  exact ⟨f u,f v,f w,h.imp (map_ne_zero f).mpr (map_ne_zero f).mpr,by
    simpa [map_ofNat] using congrArg f eq⟩

private theorem kernel_zero_of_squarefree_test (a b : ℚ) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (test : ∀ d : ℤ, d ≠ 0 → Squarefree d.natAbs → LocallySolubleQuartic ℝ a b (d:ℚ) →
      (∀ (p : ℕ) [Fact p.Prime], LocallySolubleQuartic ℚ_[p] a b (d:ℚ)) →
      LocallySolubleQuartic ℚ a b (d:ℚ))
    (S : (descentModel a b).tateShafarevich) (kill : descentShaHom a b hb hd S = 0) : S = 0 := by
  by_contra nz
  obtain ⟨r,nr,inf,fin,fail⟩ := (nonzero_descent_kernel_iff a b hb hd).mp ⟨S,nz,kill⟩
  obtain ⟨d,t,nd,nt,sf,rfl⟩ := TwistCertificate.squareclass_rep r nr
  apply fail
  apply (locallySolubleQuartic_mul_square _ _ _ _ nt).mpr
  apply test d nd sf
  · apply (locallySolubleQuartic_mul_square _ _ _ _ nt).mp
    exact rat_quartic_map (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace)
      _ _ _ (inf Rat.infinitePlace)
  · intro p hp
    let prime : Nat.Primes := ⟨p,hp.out⟩
    apply (locallySolubleQuartic_mul_square _ _ _ _ nt).mp
    exact rat_quartic_map (Padic.adicCompletionEquiv (𝓞 ℚ) prime).symm.toRingHom _ _ _
      (fin ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm prime))

theorem zero_j_six_sha_two (S : (descentModel (18:ℚ) 108).tateShafarevich)
    (two : 2 • S = 0) : S = 0 := by
  let a : ℚ := 18
  let b : ℚ := 108
  have hb : b ≠ 0 := by decide
  have hd : a^2-4*b ≠ 0 := by norm_num [a,b]
  have hd' : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by norm_num [a,b]
  let f := descentShaHom a b hb hd
  have member : f S ∈ (descentDualShaHom a b hb hd).ker :=
    (descent_dual_after_forward a b hb hd S).trans two
  rw [dual_sha_kernel_eq_second a b hb hd hd'] at member
  apply kernel_zero_of_squarefree_test a b hb hd (fun d nd sf _ => zero_j_six_forward_global d nd sf) S
  apply kernel_zero_of_squarefree_test (-2*a) (a^2-4*b) hd hd' _ (f S) member
  rw [show -2*a = -36 by norm_num [a], show a^2-4*b = -108 by norm_num [a,b]]
  exact fun d nd sf realPoint finitePoint => (zero_j_six_dual_global d nd sf realPoint finitePoint).2

end DyadicDescent
#print axioms DyadicDescent.zero_j_six_sha_two

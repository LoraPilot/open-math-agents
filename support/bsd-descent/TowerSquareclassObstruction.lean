import PersistentSplitIntersection
import SplitCoverFiber

/-! A tower in the forward kernel forces one everywhere locally soluble pair
of labels missed by every rational affine point on the isogenous model. -/
namespace DyadicDescent
open WeierstrassCurve NumberField IsDedekindDomain

theorem tower_misses_rational_squareclasses {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich) (nz : S 0 ≠ 0)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : ∀ n, 2 • S (n+1)=S n) :
    ∃ r d : K, r ≠ 0 ∧ d ≠ 0 ∧ ¬ (IsSquare r ∧ IsSquare d) ∧
      (∀ p : InfinitePlace K, SolubleSplitTwist p.Completion a B r d) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) ∧
      ∀ X Y : K, Y^2=X*(X-(a+2*B))*(X-(a-2*B)) →
        ¬ (if X=0 ∨ X=a+2*B then
          (if X=0 then IsSquare ((X-(a+2*B))/d) else IsSquare (X/r)) ∧
            IsSquare ((X-(a-2*B))/(r*d))
          else IsSquare (X/r) ∧ IsSquare ((X-(a+2*B))/d)) := by
  obtain ⟨r,d,nr,nd,miss,inf,fin,_⟩ := persistent_split_intersection a B hb hd S nz kill half
  refine ⟨r,d,nr,nd,?_,inf,fin,?_⟩
  · rintro ⟨⟨R,hR⟩,⟨D,hD⟩⟩
    have nD : D ≠ 0 := by intro z; exact nd (by simp [hD,z])
    apply miss
    refine ⟨D,0,R,1,Or.inl nD,?_,?_⟩
    · change r*D^2-(a+2*B)*0^2=d*R^2
      rw [hR,hD]; ring
    · change r*D^2-(a-2*B)*0^2=r*d*1^2
      rw [hD]; ring
  · intro X Y curve test
    have lift : ∃ u v w : K, X=r*u^2 ∧ X-(a+2*B)=d*v^2 ∧ X-(a-2*B)=r*d*w^2 ∧
        Y=r*d*u*v*w := by
      split at test
      · rename_i branch
        exact (split_cover_branch_fiber_iff a B r d X Y nr nd branch curve).mpr test
      · rename_i other
        exact (split_cover_fiber_iff a B r d X Y nr nd (fun h => other (.inl h))
          (fun h => other (.inr (sub_eq_zero.mp h))) curve).mpr test
    obtain ⟨u,v,w,hx,hv,hw,_⟩ := lift
    apply miss
    exact ⟨u,1,v,w,Or.inr one_ne_zero,by simpa [←hx] using hv,by simpa [←hx] using hw⟩

end DyadicDescent
#print axioms DyadicDescent.tower_misses_rational_squareclasses

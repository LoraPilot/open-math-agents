import PersistentSplitIntersection
import UniformSplitLabels

/-! A tower on the split model forces a locally soluble pair outside the four
explicit squareclass pairs represented by rational two-torsion. -/
namespace DyadicDescent
open WeierstrassCurve NumberField IsDedekindDomain

theorem tower_excludes_torsion_labels {K : Type} [Field K] [NumberField K] [DecidableEq K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich) (nz : S 0 ≠ 0)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : ∀ n, 2 • S (n+1)=S n) :
    let e := a+2*B
    let f := a-2*B
    ∃ r d : K, r ≠ 0 ∧ d ≠ 0 ∧
      (∀ p : InfinitePlace K, SolubleSplitTwist p.Completion a B r d) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) ∧
      ¬ ((IsSquare r ∧ IsSquare d) ∨
         (IsSquare (e*f/r) ∧ IsSquare (-e/d)) ∨
         (IsSquare (e/r) ∧ IsSquare (e*(e-f)/d)) ∨
         (IsSquare (f/r) ∧ IsSquare ((f-e)/d))) := by
  intro e f
  obtain ⟨r,d,nr,nd,miss,inf,fin,_⟩ := persistent_split_intersection a B hb hd S nz kill half
  have ef : e*f ≠ 0 := by
    change (a+2*B)*(a-2*B) ≠ 0
    rwa [show (a+2*B)*(a-2*B)=a^2-4*B^2 by ring]
  have ne := left_ne_zero_of_mul ef
  have nf := right_ne_zero_of_mul ef
  have diff : f ≠ e := by
    intro h
    apply hb
    have z : B=0 := by dsimp [e,f] at h; linear_combination -h/4
    simp [z]
  have test (X : K) (curve : (0:K)^2=X*(X-e)*(X-f)) :
      ¬ (IsSquare ((if X=0 then (X-e)*(X-f) else X)/r) ∧
        IsSquare ((if X=e then X*(X-f) else X-e)/d)) := by
    intro h
    obtain ⟨u,v,w,hx,hv,hw,_⟩ := (uniform_split_fiber_iff a B r d X 0 nr nd ne curve).mpr h
    apply miss
    exact ⟨u,1,v,w,Or.inr one_ne_zero,by simpa [←hx] using hv,by simpa [←hx] using hw⟩
  refine ⟨r,d,nr,nd,inf,fin,?_⟩
  rintro (⟨⟨R,hR⟩,⟨D,hD⟩⟩ | root | root | root)
  · apply miss
    have nD : D ≠ 0 := by intro z; exact nd (by simp [hD,z])
    refine ⟨D,0,R,1,Or.inl nD,?_,?_⟩
    · change r*D^2-(a+2*B)*0^2=d*R^2
      rw [hR,hD]; ring
    · change r*D^2-(a-2*B)*0^2=r*d*1^2
      rw [hD]; ring
  · exact test 0 (by simp) (by simpa [Ne.symm ne] using root)
  · exact test e (by simp) (by simpa [ne] using root)
  · exact test f (by simp) (by simpa [nf,diff] using root)

end DyadicDescent
#print axioms DyadicDescent.tower_excludes_torsion_labels

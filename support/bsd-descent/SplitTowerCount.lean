import SplitTwistSquareclasses
import FiniteSplitPairs
import PersistentSplitIntersection
import Mathlib.Data.Set.Card

/-! A tower forces a strict deficit in the number of globally represented split labels. -/
namespace DyadicDescent
open IsDedekindDomain NumberField

theorem tower_strict_all_places_count {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich) (nz : S 0 ≠ 0)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : ∀ n, 2 • S (n+1)=S n) :
    let labels (P : Kˣ → Kˣ → Prop) : Set (SplitLabelClass K × SplitLabelClass K) :=
      {q | ∃ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d)=q ∧ P r d}
    let globalPairs := labels (fun r d => SolubleSplitTwist K a B r d)
    let localPairs := labels (fun r d => (∀ v : InfinitePlace K, SolubleSplitTwist v.Completion a B r d) ∧
      ∀ p : HeightOneSpectrum (𝓞 K),
      SolubleSplitTwist (p.adicCompletion K) a B r d)
    globalPairs.ncard < localPairs.ncard := by
  intro labels globalPairs localPairs
  have nb : B ≠ 0 := by intro z; exact hb (by simp [z])
  have finite : localPairs.Finite := (finite_locally_soluble_split_pairs a B nb hd).subset (by
    rintro q ⟨r,d,h,_,fin⟩
    exact ⟨r,d,h,fin⟩)
  apply Set.ncard_lt_ncard _ finite
  constructor
  · rintro q ⟨r,d,hq,u,v,x,y,uv,hx,hy⟩
    have extendSol (V : Type) [Field V] [Algebra K V] : SolubleSplitTwist V a B r d := by
      let j := algebraMap K V
      refine ⟨j u,j v,j x,j y,uv.imp ((map_ne_zero j).mpr) ((map_ne_zero j).mpr),?_,?_⟩
      · simpa [j,map_ofNat] using congrArg j hx
      · simpa [j,map_ofNat] using congrArg j hy
    exact ⟨r,d,hq,fun p => extendSol p.Completion,fun p => extendSol (p.adicCompletion K)⟩
  · intro incl
    obtain ⟨r,d,nr,nd,miss,inf,fin,_⟩ := persistent_split_intersection a B hb hd S nz kill half
    let R := Units.mk0 r nr
    let D := Units.mk0 d nd
    obtain ⟨s,t,eq,sol⟩ := incl (show (QuotientGroup.mk R,QuotientGroup.mk D) ∈ localPairs from
      ⟨R,D,rfl,inf,fin⟩)
    exact miss (split_twist_of_equal_classes a B s t R D
      (congrArg Prod.fst eq.symm) (congrArg Prod.snd eq.symm) sol)

theorem tower_strict_split_count {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich) (nz : S 0 ≠ 0)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : ∀ n, 2 • S (n+1)=S n) :
    let labels (P : Kˣ → Kˣ → Prop) : Set (SplitLabelClass K × SplitLabelClass K) :=
      {q | ∃ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d)=q ∧ P r d}
    let globalPairs := labels (fun r d => SolubleSplitTwist K a B r d)
    let localPairs := labels (fun r d => ∀ p : HeightOneSpectrum (𝓞 K),
      SolubleSplitTwist (p.adicCompletion K) a B r d)
    globalPairs.ncard < localPairs.ncard := by
  intro labels globalPairs localPairs
  have nb : B ≠ 0 := by intro z; exact hb (by simp [z])
  apply (tower_strict_all_places_count a B hb hd S nz kill half).trans_le
  apply Set.ncard_le_ncard _ (finite_locally_soluble_split_pairs a B nb hd)
  rintro q ⟨r,d,h,_,fin⟩
  exact ⟨r,d,h,fin⟩

end DyadicDescent
#print axioms DyadicDescent.tower_strict_split_count
#print axioms DyadicDescent.tower_strict_all_places_count

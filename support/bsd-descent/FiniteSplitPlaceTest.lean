import SplitTowerCount

/-! A finite squareclass candidate list admits a single finite set of places
testing simultaneous solubility for every representative on the list. -/
namespace DyadicDescent
open NumberField IsDedekindDomain

theorem finite_split_place_test {K : Type} [Field K] [NumberField K]
    (a B : K) (candidates : Finset (SplitLabelClass K × SplitLabelClass K)) :
    let Place := InfinitePlace K ⊕ HeightOneSpectrum (𝓞 K)
    let test (r d : Kˣ) : Place → Prop := Sum.elim
      (fun v => SolubleSplitTwist v.Completion a B r d)
      (fun p => SolubleSplitTwist (p.adicCompletion K) a B r d)
    ∃ places : Finset Place, places.card ≤ candidates.card ∧
      ∀ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d) ∈ candidates →
        ((∀ v ∈ places, test r d v) ↔ ∀ v, test r d v) := by
  classical
  intro Place test
  let fails (c : SplitLabelClass K × SplitLabelClass K) (v : Place) :=
    ∃ r d : Kˣ, (QuotientGroup.mk r,QuotientGroup.mk d)=c ∧ ¬test r d v
  let bad := candidates.filter (fun c => ∃ v, fails c v)
  have pick (c : bad) : ∃ v, fails c.val v := (Finset.mem_filter.mp c.property).2
  let places := bad.attach.image (fun c => (pick c).choose)
  refine ⟨places,Finset.card_image_le.trans (by simpa using Finset.card_filter_le candidates _),?_⟩
  intro r d mem
  refine ⟨fun pass v => ?_,fun all w _ => all w⟩
  by_contra miss
  let c : bad := ⟨_,Finset.mem_filter.mpr ⟨mem,v,r,d,rfl,miss⟩⟩
  obtain ⟨s,t,eq,absent⟩ := (pick c).choose_spec
  apply absent
  have good := pass (pick c).choose (Finset.mem_image_of_mem _ (Finset.mem_attach _ c))
  have hs := congrArg Prod.fst eq
  have ht := congrArg Prod.snd eq
  cases h : (pick c).choose with
  | inl w => rw [h] at good; exact split_twist_of_equal_classes a B r d s t hs ht good
  | inr w => rw [h] at good; exact split_twist_of_equal_classes a B r d s t hs ht good

end DyadicDescent
#print axioms DyadicDescent.finite_split_place_test

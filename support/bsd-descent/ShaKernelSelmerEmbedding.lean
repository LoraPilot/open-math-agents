import QuarticValuation
import TangentSelmerSupport
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

namespace DyadicDescent

/-- Equal squareclasses of quartic labels determine the same kernel element. -/
theorem quartic_label_injective {K A : Type} [Field K] (a b : K) (d : A → Kˣ)
    (test : ∀ s t, s = t ↔ LocallySolubleQuartic K a b ((d s : K)*(d t : K))) :
    Function.Injective (fun s => (QuotientGroup.mk (d s) :
      Kˣ ⧸ (powMonoidHom (α := Kˣ) 2).range)) := by
  intro s t eq
  obtain ⟨u, hu⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have ratio := congrArg Units.val hu
  rw [Units.val_div_eq_div_val] at ratio
  change ((u^2 : Kˣ) : K) = (d s : K) / (d t : K) at ratio
  rw [Units.val_pow_eq_pow_val] at ratio
  have prod : (d s : K)*(d t : K) = ((u : K)*(d t : K))^2 := by
    have h := (eq_div_iff (d t).ne_zero).mp ratio
    rw [←h]
    ring
  apply (test s t).mpr
  refine ⟨1,0,(u : K)*(d t : K),Or.inl one_ne_zero,?_⟩
  simp [prod] <;> ring

open NumberField IsDedekindDomain

/-- Each isogeny kernel admits one finite exceptional set for all of its labels,
including when the model has nonintegral coefficients. -/
theorem sha_kernel_selmer_embedding {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
      Nonempty ((descentShaHom a b hb hd).ker ↪ selmerGroup (K := K) (S := S) (n := 2)) := by
  classical
  let Δ := a^2-4*b
  let supp := HeightOneSpectrum.Support (𝓞 K) (K := K)
  refine ⟨(supp (-2*a) ∪ supp Δ) ∪ supp Δ⁻¹, ?_, ?_⟩
  · exact ((HeightOneSpectrum.Support.finite _ _).union
      (HeightOneSpectrum.Support.finite _ _)).union (HeightOneSpectrum.Support.finite _ _)
  obtain ⟨r,loc,test⟩ := sha_kernel_quartic_labels a b hb hd
  let u := fun s => Units.mk0 (r s) (loc s).1
  have inj := quartic_label_injective a b u test
  refine ⟨⟨fun s => ⟨QuotientGroup.mk (u s), ?_⟩, fun _ _ h => inj (congrArg Subtype.val h)⟩⟩
  apply squareclass_mem_selmer_of_even
  intro p hp
  have bound {x : K} (h : p ∉ supp x) : p.valuation K x ≤ 1 := le_of_not_gt h
  have ha := bound (x := -2*a) (fun h => hp (Or.inl (Or.inl h)))
  have hΔ := bound (x := Δ) (fun h => hp (Or.inl (Or.inr h)))
  have hi := bound (x := Δ⁻¹) (fun h => hp (Or.inr h))
  rw [map_inv₀] at hi
  have pos : 0 < p.valuation K Δ := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hd)
  exact even_valuation_of_local_descent a b (r s) (loc s).1 p ha
    (le_antisymm hΔ ((inv_le_one₀ pos).mp hi)) ((loc s).2.2 p)

end DyadicDescent
#print axioms DyadicDescent.sha_kernel_selmer_embedding

import TangentGaloisCochain

namespace DyadicDescent
open scoped Classical

/-- Under a compatible embedding of splitting fields, restricting the global
sign cochain gives the sign cochain formed from the embedded radicals. -/
theorem tangent_cochain_restrict {K L V W A D : Type*} [Field K] [Field L] [Field V] [Field W]
    [Algebra K L] [Algebra V W] [AddCommGroup A] [AddCommGroup D]
    (ι : L →+* W) (φ : A →+ D) (g : L ≃ₐ[K] L) (h : W ≃ₐ[V] W)
    (t m B v : L) (T U : A) (ht : h (ι t)=ι (g t)) (hv : h (ι v)=ι (g v)) :
    φ (tangentGaloisCochain t m B v T U g)=
      tangentGaloisCochain (ι t) (ι m) (ι B) (ι v) (φ T) (φ U) h := by
  have swap : decide (h (ι t) ≠ ι t)=decide (g t ≠ t) := by simp [ht,ι.injective.eq_iff]
  let i := decide (g t ≠ t)
  have sign : tangentActionSign h.toRingEquiv (ι m) (ι B) (ι v) i=
      ι (tangentActionSign g.toRingEquiv m B v i) := by
    cases i <;> simp [tangentActionSign,hv,map_div₀]
  have minus (x : L) : radicalMinus (ι x)=radicalMinus x := by
    simp only [radicalMinus,←map_one ι,←map_neg,ι.injective.eq_iff]
  unfold tangentGaloisCochain
  rw [swap]
  change φ ((if radicalMinus (tangentActionSign g.toRingEquiv m B v i) then T else 0)+
    (if i then U else 0))=_
  rw [map_add]
  change _=(if radicalMinus (tangentActionSign h.toRingEquiv (ι m) (ι B) (ι v) i) then φ T else 0)+
    (if i then φ U else 0)
  rw [sign,minus]
  split <;> cases i <;> simp_all
end DyadicDescent
#print axioms DyadicDescent.tangent_cochain_restrict

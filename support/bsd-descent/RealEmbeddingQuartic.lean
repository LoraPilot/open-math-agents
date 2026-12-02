import QuarticShaMembership
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace

namespace DyadicDescent
open NumberField

/-- A quartic soluble at every infinite completion has a point under each real embedding. -/
theorem quartic_at_real_embedding {K : Type} [Field K] [NumberField K] (a b r : K)
    (inf : ∀ v : InfinitePlace K, LocallySolubleQuartic v.Completion a b r)
    (e : K →ₐ[ℚ] ℝ) : LocallySolubleQuartic ℝ (e a) (e b) (e r) := by
  let φ := Complex.ofRealHom.comp e.toRingHom
  have real : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    ext x
    simp [φ]
  let v := InfinitePlace.mk φ
  have hv : v.IsReal := ⟨φ,real,rfl⟩
  let f := InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
  have agree (x : K) : f (algebraMap K v.Completion x) = e x := by
    apply Complex.ofReal_injective
    change ((InfinitePlace.Completion.extensionEmbeddingOfIsReal hv
      ((WithAbs.equiv v.1).symm x : WithAbs v.1) : ℝ) : ℂ) = _
    rw [InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply,
      InfinitePlace.embedding_of_isReal_apply]
    exact RingHom.congr_fun (InfinitePlace.embedding_mk_eq_of_isReal real) x
  obtain ⟨u,z,w,n,h⟩ := inf v
  refine ⟨f u,f z,f w,n.imp (map_ne_zero f).mpr (map_ne_zero f).mpr,?_⟩
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,agree,Algebra.algebraMap_self,
    RingHom.id_apply] using congrArg f h

end DyadicDescent
#print axioms DyadicDescent.quartic_at_real_embedding

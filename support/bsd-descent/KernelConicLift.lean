import QuarticNormObstruction
import TangentQuadraticLift

/-! Isolate the quadratic norm local-global input needed to lift a forward Sha kernel class in H¹. -/

namespace DyadicDescent
open WeierstrassCurve Affine ContinuousCohomology NumberField IsDedekindDomain

theorem forward_sha_has_dual_h1_lift_of_norm_principle {K : Type} [Field K] [NumberField K]
    (a b : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (normPrinciple : ∀ r : K, r ≠ 0 →
      (∀ p : InfinitePlace K, ∃ x y : p.Completion,
        x^2-algebraMap K _ r*y^2=algebraMap K _ b) →
      (∀ p : HeightOneSpectrum (𝓞 K), ∃ x y : p.adicCompletion K,
        x^2-algebraMap K _ r*y^2=algebraMap K _ b) →
      ∃ x y : K, x^2-r*y^2=b)
    (S : (descentModel a b).tateShafarevich) (kill : descentShaHom a b hb hd S=0) :
    ∃ z : cocycles (descentModel (-2*a) (a^2-4*b)).galoisRepresentation 1,
      (ContinuousCohomology.map (ContinuousMonoidHom.id (Field.absoluteGaloisGroup K))
        (descentDualRepresentation a b hb hd) 1).hom (π _ 1 z)=S.val := by
  obtain ⟨q,rep,hP,r,t,nr,tr,hq⟩ := descent_kernel_quadratic a b hb hd S kill
  have nt : t ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  obtain ⟨inf,fin⟩ := (quadratic_mem_sha_iff a b r hb hd nr t nt tr q hP hq).mp (rep.symm ▸ S.property)
  have infChar (p : InfinitePlace K) : CharZero p.Completion := Algebra.charZero_of_charZero K _
  have finChar (p : HeightOneSpectrum (𝓞 K)) : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
  obtain ⟨x,y,eq⟩ := normPrinciple r nr
    (fun p => norm_of_soluble_ratio_quartic a b r nr (inf p))
    (fun p => norm_of_soluble_ratio_quartic a b r nr (fin p))
  obtain ⟨z,hz⟩ := quadratic_lift_of_conic_point a b r (2*x) 1 (2*y) 1 hb hd t nt tr
    (by linear_combination 4*eq) (by simp [hb]) hP q hq
  exact ⟨z,hz.trans rep⟩

end DyadicDescent
#print axioms DyadicDescent.forward_sha_has_dual_h1_lift_of_norm_principle

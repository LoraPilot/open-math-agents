import GeneralLocalQuartic
import GeneralQuarticCoboundary
import GeneralIsogenySha

namespace DyadicDescent
open WeierstrassCurve.Affine ContinuousCohomology
open scoped Classical

theorem quadratic_class_zero_iff_quartic {K : Type} [Field K] [CharZero K]
    (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (t : AlgebraicClosure K)
    (nt : t ≠ 0) (tr : t^2=algebraMap K _ r)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (values : ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
      if g.toAlgHom t=t then 0 else Point.some 0 0 hT) :
    π _ 1 z = 0 ↔ ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧
      r*w^2=r^2*u^4-2*a*r*u^2*v^2+(a^2-4*b)*v^4 := by
  let E := descentModel a b
  let L := AlgebraicClosure K
  let j := algebraMap K L
  have base : E.baseChange L = descentModel (j a) (j b) := by
    ext <;> simp [E,j,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have : IsGalois K L := IsGalois.mk
  constructor
  · intro zero
    obtain ⟨P,hP⟩ := DescentPrincipal.inhom_of_π_eq_zero z zero
    exact quartic_of_coboundary a b r hb hd t nt tr _ base
      (fun g => Point.map (W' := E) g.toAlgHom) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      hT P (fun g => (hP g).symm.trans (values g))
  · rintro ⟨u,v,w,n,H⟩
    have quartic : t^2*(j w)^2=(t^2)^2*(j u)^4-2*j a*t^2*(j u)^2*(j v)^2+
        ((j a)^2-4*j b)*(j v)^4 := by
      rw [tr]; simpa [j,map_ofNat] using congrArg j H
    obtain ⟨_,P,hP⟩ := general_quartic_coboundary _ (j a) (j b) t (j u) (j v) (j w)
      ((map_ne_zero j).mpr hb) (by simpa [j,map_ofNat] using (map_ne_zero j).mpr hd) nt base
      (n.imp (map_ne_zero j).mpr (map_ne_zero j).mpr) quartic
      (fun g : L ≃ₐ[K] L => g.toRingEquiv) (fun g => Point.map (W' := E) g.toAlgHom)
      (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun g => by
        refine ⟨g.commutes _,g.commutes _,g.commutes _,g.commutes _,g.commutes _,?_⟩
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        rw [←map_pow,tr]; exact g.commutes _)
    exact DescentPrincipal.π_eq_zero_of_inhom z P (fun g => (values g).trans (hP g).symm)

end DyadicDescent
#print axioms DyadicDescent.quadratic_class_zero_iff_quartic

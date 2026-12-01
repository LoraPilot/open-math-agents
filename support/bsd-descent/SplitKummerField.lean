import HalfRadicals
import SplitKernelTower

/-! Coordinate field of the half attached to a point of the split quadrics. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch.TwoDescent

theorem split_quadric_half_field {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
    (F : IntermediateField K L) (a B r d u x y : K) (R D : L)
    (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0)
    (hx : r*u^2-(a+2*B)=d*x^2) (hy : r*u^2-(a-2*B)=r*d*y^2)
    (hR : R^2=algebraMap K L r) (hD : D^2=algebraMap K L d) :
    let j := algebraMap K L
    let W := descentModel (-2*j a) ((j a)^2-4*(j B)^2)
    let X := j (r*u^2)
    halfX X (R*j u) (D*j x) (R*D*j y) ∈ F ∧
      halfY W X (R*j u) (D*j x) (R*D*j y) ∈ F ↔ R ∈ F ∧ D ∈ F := by
  intro j W X
  have h0 : X-0=(R*j u)^2 := by simp [X,j,mul_pow,hR]
  have h1 : X-j (a+2*B)=(D*j x)^2 := by rw [←map_sub,hx,map_mul,map_pow,mul_pow,hD]
  have h2 : X-j (a-2*B)=(R*D*j y)^2 := by rw [←map_sub,hy,map_mul,map_mul,map_pow,mul_pow,mul_pow,hR,hD]
  have dis : (a+2*B)*(a-2*B) ≠ 0 := by convert hd using 1; ring
  have n1 := left_ne_zero_of_mul dis
  have n2 := right_ne_zero_of_mul dis
  rw [half_coordinates_mem_iff F W (by exact F.zero_mem) (by exact F.zero_mem)
    (F.algebraMap_mem _) (F.zero_mem) (F.algebraMap_mem _) (F.algebraMap_mem _)
    (Ne.symm ((map_ne_zero j).mpr n1)) (Ne.symm ((map_ne_zero j).mpr n2))
    (show j (a+2*B) ≠ j (a-2*B) by
      intro eq; have h := j.injective eq; apply nb
      linear_combination h/4) h0 h1 h2]
  have unscale (z : L) (k : K) (hk : k ≠ 0) (mem : z*j k ∈ F) : z ∈ F := by
    simpa [hk,j] using F.div_mem mem (F.algebraMap_mem k)
  constructor
  · rintro ⟨m0,m1,m2⟩
    by_cases hu : u=0
    · subst u
      have nx : x ≠ 0 := by rintro rfl; apply n1; linear_combination -hx
      have ny : y ≠ 0 := by rintro rfl; apply n2; linear_combination -hy
      have dm := unscale _ _ nx m1
      have dn : D ≠ 0 := by rintro rfl; exact ((map_ne_zero j).mpr nd) (by simpa using hD.symm)
      exact ⟨by simpa [dn] using F.div_mem (unscale _ _ ny m2) dm,dm⟩
    · have rm := unscale _ _ hu m0
      by_cases nx : x=0
      · subst x
        have ny : y ≠ 0 := by
          rintro rfl; apply nb
          linear_combination (hy-hx)/4
        have rn : R ≠ 0 := by rintro rfl; exact ((map_ne_zero j).mpr nr) (by simpa using hR.symm)
        exact ⟨rm,by simpa [mul_comm R D,rn] using F.div_mem (unscale _ _ ny m2) rm⟩
      · exact ⟨rm,unscale _ _ nx m1⟩
  · rintro ⟨rm,dm⟩
    exact ⟨F.mul_mem rm (F.algebraMap_mem _),F.mul_mem dm (F.algebraMap_mem _),
      F.mul_mem (F.mul_mem rm dm) (F.algebraMap_mem _)⟩

/-- The Kummer coboundary at an automorphism vanishes precisely on the common
kernel of the two quadratic characters, also at a vanishing radical. -/
theorem split_quadric_coboundary_zero_iff {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] [Algebra K L] [DecidableEq L] (g : L ≃ₐ[K] L)
    (a B r d u x y : K) (R D : L) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (nr : r ≠ 0) (nd : d ≠ 0) (hx : r*u^2-(a+2*B)=d*x^2)
    (hy : r*u^2-(a-2*B)=r*d*y^2) (hR : R^2=algebraMap K L r) (hD : D^2=algebraMap K L d) :
    let j := algebraMap K L
    let E := descentModel (-2*a) (a^2-4*B^2)
    let X := j (r*u^2)
    let U := halfX X (R*j u) (D*j x) (R*D*j y)
    let V := halfY (descentModel (-2*j a) ((j a)^2-4*(j B)^2)) X (R*j u) (D*j x) (R*D*j y)
    ∀ h : (E.baseChange L).Nonsingular U V,
      Affine.Point.map (W' := E) g.toAlgHom (Affine.Point.some U V h) -
        Affine.Point.some U V h = 0 ↔ g R = R ∧ g D = D := by
  intro j E X U V h
  let F : IntermediateField K L := {
    g.toRingHom.eqLocusField (RingHom.id L) with
    algebraMap_mem' := fun k => g.commutes k }
  rw [sub_eq_zero,Affine.Point.map_some,Affine.Point.some.injEq]
  exact split_quadric_half_field F a B r d u x y R D nb hd nr nd hx hy hR hD

end DyadicDescent
#print axioms DyadicDescent.split_quadric_half_field
#print axioms DyadicDescent.split_quadric_coboundary_zero_iff

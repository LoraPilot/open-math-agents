import GeneralIsogenyPoint
import TangentRadical

namespace DyadicDescent
open WeierstrassCurve
open scoped Classical

/-- On the isogenous curve, changing the sign of sqrt(b) translates the
nonkernel two-torsion point by the rational kernel point. -/
theorem tangent_twotorsion_roots {F : Type*} [Field F] [CharZero F]
    (a b B : F) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (root : B^2=b) :
    let E := descentModel (-2*a) (a^2-4*b)
    ∃ (hT : E.Nonsingular 0 0) (hU : E.Nonsingular (a+2*B) 0)
      (hV : E.Nonsingular (a-2*B) 0),
      let T := Affine.Point.some 0 0 hT
      let U := Affine.Point.some (a+2*B) 0 hU
      T+T=0 ∧ U+U=0 ∧ U+T=Affine.Point.some (a-2*B) 0 hV := by
  intro E
  have disc : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]
    exact mul_ne_zero (by norm_num) hb
  have factor : (a+2*B)*(a-2*B)=a^2-4*b := by linear_combination -4*root
  have nx : a+2*B ≠ 0 := fun h => hd (by rw [←factor,h,zero_mul])
  refine ⟨model_smooth _ _ hd disc (by ring),model_smooth _ _ hd disc ?_,
    model_smooth _ _ hd disc ?_,?_⟩
  · linear_combination -4*(a+2*B)*root
  · linear_combination -4*(a-2*B)*root
  · dsimp only
    refine ⟨?_,?_,?_⟩
    · apply Affine.Point.add_self_of_Y_eq
      simp [E,descentModel,Affine.negY]
    · apply Affine.Point.add_self_of_Y_eq
      simp [E,descentModel,Affine.negY]
    · rw [Affine.Point.add_of_X_ne nx,Affine.Point.some.injEq]
      constructor <;> simp [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,
        Affine.slope,nx,E,descentModel] <;> ring


/-- Both nonkernel roots on the isogenous curve map to the distinguished
two-torsion point on the next curve; the kernel root maps to infinity. -/
theorem tangent_twotorsion_isogeny_image {F : Type*} [Field F] [CharZero F]
    (a b B : F) (hd : a^2-4*b ≠ 0) (disc : (-2*a)^2-4*(a^2-4*b) ≠ 0) (root : B^2=b)
    (hT : (descentModel (-2*a) (a^2-4*b)).Nonsingular 0 0)
    (hU : (descentModel (-2*a) (a^2-4*b)).Nonsingular (a+2*B) 0) :
    ∃ hQ, descentIsogeny _ _ hd disc (.some 0 0 hT)=0 ∧
      descentIsogeny _ _ hd disc (.some (a+2*B) 0 hU)=.some 0 0 hQ := by
  have factor : (a+2*B)*(a-2*B)=a^2-4*b := by linear_combination -4*root
  have nx : a+2*B ≠ 0 := fun h => hd (by rw [←factor,h,zero_mul])
  have d2 : (-2*(-2*a))^2-4*((-2*a)^2-4*(a^2-4*b)) ≠ 0 := by
    rw [show (-2*(-2*a))^2-4*((-2*a)^2-4*(a^2-4*b))=16*(a^2-4*b) by ring]
    exact mul_ne_zero (by norm_num) hd
  exact ⟨model_smooth _ _ disc d2 (by ring),by simp [descentIsogeny],by simp [descentIsogeny,nx]⟩

end DyadicDescent
#print axioms DyadicDescent.tangent_twotorsion_roots
#print axioms DyadicDescent.tangent_twotorsion_isogeny_image

import GeneralIsogenyPoint
import TangentLocalPreimage

namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

private theorem add_root_by_chord {F : Type*} [Field F] [CharZero F]
    (a d X Y e X' Y' : F) (ne : X ≠ e)
    (cx : (Y/(X-e))^2+2*a-X-e=X') (cy : (Y/(X-e))*(X-X')-Y=Y') :
    let E := descentModel (-2*a) d
    ∀ (h : E.Nonsingular X Y) (he : E.Nonsingular e 0) (h' : E.Nonsingular X' Y'),
      Point.some X Y h+Point.some e 0 he=Point.some X' Y' h' := by
  intro E h he h'
  rw [Point.add_of_X_ne ne,Point.some.injEq]
  have sl : E.slope X e Y 0=Y/(X-e) := by simp [Affine.slope,ne]
  rw [sl]
  have ax : E.addX X e (Y/(X-e))=X' := by simpa [E,Affine.addX,descentModel] using cx
  refine ⟨ax,?_⟩
  simp only [Affine.addY,Affine.negY,Affine.negAddY,ax]
  change -((Y/(X-e))*(X'-X)+Y)-0*X'-0=Y'
  linear_combination cy

/-- With the two descent roots exchanged, the conjugate local lift differs
from the original one by the point at a+2kl. -/
theorem local_swap_translation {F : Type*} [Field F] [CharZero F] (a b p k l : F)
    (rel : p^2=k^2+a+l^2) (nk : k ≠ 0) (nx : 2*k^2+a+2*p*k ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    let X := 2*k^2+a+2*p*k
    let X' := 2*l^2+a+2*p*l
    let e := a+2*k*l
    ∀ (h : E.Nonsingular X (2*k*X)) (he : E.Nonsingular e 0) (h' : E.Nonsingular X' (-2*l*X')),
      Point.some X' (-2*l*X') h'-Point.some X (2*k*X) h=Point.some e 0 he := by
  intro E X X' e h he h'
  obtain ⟨ne,cx,cy⟩ := local_swap_chord a p k l rel nk nx
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (add_root_by_chord a _ _ _ _ _ _ ne cx cy h he h').symm

/-- With the descent root fixed, negating the abscissa radical translates
the local lift by the rational kernel point. -/
theorem local_fixed_translation {F : Type*} [Field F] [CharZero F] (a b p k : F)
    (nx : 2*k^2+a+2*p*k ≠ 0) :
    let E := descentModel (-2*a) (a^2-4*b)
    let X := 2*k^2+a+2*p*k
    let X' := 2*k^2+a-2*p*k
    ∀ (h : E.Nonsingular X (2*k*X)) (he : E.Nonsingular 0 0) (h' : E.Nonsingular X' (-2*k*X')),
      Point.some X' (-2*k*X') h'-Point.some X (2*k*X) h=Point.some 0 0 he := by
  intro E X X' h he h'
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm,eq_comm]
  apply add_root_by_chord a _ _ _ _ _ _ nx _ _ h he h'
  · simp [nx,X,X']; ring
  · simp [nx,X,X']; ring
end DyadicDescent
#print axioms DyadicDescent.local_swap_translation
#print axioms DyadicDescent.local_fixed_translation

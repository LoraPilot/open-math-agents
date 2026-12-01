import PersistentSplitIntersection
import RamifiedNormResidue

/-! Three simultaneous quadratic norm conditions on the tower-selected squareclasses. -/
namespace DyadicDescent

private theorem affine_norm_of_homogeneous {F : Type*} [Field F] [CharZero F]
    (s m x y v : F) (ns : s ≠ 0) (nonzero : x ≠ 0 ∨ y ≠ 0 ∨ v ≠ 0)
    (eq : x^2-s*y^2=m*v^2) : ∃ X Y : F, X^2-s*Y^2=m := by
  by_cases nv : v=0
  · subst v
    have ny : y ≠ 0 := by
      rintro rfl
      simp_all
    have root : (x/y)^2=s := by
      field_simp [ny]
      linear_combination eq
    have nz : x/y ≠ 0 := fun h => ns (by simpa [h] using root.symm)
    refine ⟨(m+1)/2,(m-1)/(2*(x/y)),?_⟩
    have nx : x ≠ 0 := fun h => nz (by simp [h])
    rw [←root]; field_simp [nz,ny,nx]; ring
  · refine ⟨x/v,y/v,?_⟩
    field_simp [nv]
    linear_combination eq

theorem norms_of_split_twist {K V : Type} [Field K] [Field V] [CharZero V] [Algebra K V]
    (a B r d : K) (nr : r ≠ 0) (nd : d ≠ 0) (sol : SolubleSplitTwist V a B r d) :
    let f := algebraMap K V
    (∃ X Y : V, X^2-f r*f d*Y^2=f r*(f a+2*f B)) ∧
    (∃ X Y : V, X^2-f d*Y^2=(f a-2*f B)/f r) ∧
    (∃ X Y : V, X^2-f r*Y^2= -(4*f B)/f d) := by
  intro f
  obtain ⟨u,v,x,y,uv,hx,hy⟩ := sol
  change f r*u^2-(f a+2*f B)*v^2=f d*x^2 at hx
  change f r*u^2-(f a-2*f B)*v^2=f r*f d*y^2 at hy
  have rr := (map_ne_zero f).mpr nr
  have dd := (map_ne_zero f).mpr nd
  refine ⟨affine_norm_of_homogeneous _ _ (f r*u) x v (mul_ne_zero rr dd)
    (uv.elim (fun h => Or.inl (mul_ne_zero rr h)) (fun h => Or.inr (Or.inr h))) ?_,
    affine_norm_of_homogeneous _ _ u y v dd (uv.imp_right Or.inr) ?_,
    affine_norm_of_homogeneous _ _ x y v rr ?_ ?_⟩
  · linear_combination f r*hx
  · field_simp [rr]; linear_combination hy
  · by_contra! h
    obtain ⟨rfl,_,rfl⟩ := h
    simp_all
  · field_simp [dd]; linear_combination hy-hx

end DyadicDescent
#print axioms DyadicDescent.norms_of_split_twist

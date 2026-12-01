import SplitWitnessDescent

/-! Projective split-quadric descent for a local principal witness. -/
namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

theorem projective_split_witness_descent {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [IsGalois K L] (a B r d : K) (t q : L) (E : Affine K)
    (nr : r ≠ 0) (nd : d ≠ 0) (tr : t^2=algebraMap K L r) (qd : q^2=algebraMap K L d) :
    let j := algebraMap K L (a+2*B)
    let k := algebraMap K L (a-2*B)
    let W := E.baseChange L
    ∀ (_ : W = descentModel (-(j+k)) (j*k)) (_ : 0 ≠ j) (_ : 0 ≠ k) (_ : j ≠ k)
      (hi : W.Nonsingular 0 0) (hj : W.Nonsingular j 0) (hk : W.Nonsingular k 0)
      (_ : Point.some j 0 hj+Point.some 0 0 hi=Point.some k 0 hk)
      (_ : Point.some 0 0 hi+Point.some 0 0 hi=0) (P : W.Point),
      (∀ g : L ≃ₐ[K] L, Point.map (W' := E) g.toAlgHom P-P =
        (if g t=t then 0 else Point.some _ _ hj)+(if g q=q then 0 else Point.some _ _ hi)) →
      ∃ u v x y : K, (u ≠ 0 ∨ v ≠ 0) ∧ r*u^2-(a+2*B)*v^2=d*x^2 ∧
        r*u^2-(a-2*B)*v^2=r*d*y^2 := by
  intro j k W model ij ik jk hi hj hk sum two P act
  classical
  by_cases fix : ∀ g : L ≃ₐ[K] L, Point.map (W' := E) g.toAlgHom P=P
  · obtain ⟨u,x,y,nu,hx,hy⟩ := (split_character_fixed_iff_infinity r d nr nd t q tr qd
      (Point.some j 0 hj) (Point.some 0 0 hi) (Point.some_ne_zero _) (Point.some_ne_zero _)
      (fun eq => ij ((Point.some.injEq ..).mp eq).1.symm) two P _ act).mp fix
    exact ⟨u,0,x,y,Or.inl nu,by simpa using hx,by simpa using hy⟩
  obtain ⟨g,moved⟩ := not_forall.mp fix
  obtain ⟨x,y,hp,rfl,ny,xi,xj,xk,eq⟩ :=
    moved_split_witness_coordinates E (a+2*B) (a-2*B) model P g moved
  have nt : t ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
  have nq : q ≠ 0 := by rintro rfl; exact nd (by simpa using qd.symm)
  obtain ⟨u,v,w,hv,hw⟩ := affine_split_witness_descent a B r d t q x y nt nq tr qd W
    (by rw [model]; rfl) (by change W.a₂= -(0+j+k); rw [model,zero_add]; rfl) (by rw [model]; rfl)
    xi xj xk ny ij ik jk eq hi hj hk hp sum (fun σ => ⟨(E.baseChange_nonsingular σ.toAlgHom.injective _ _).mpr hp,by
      have h := act σ
      rw [Point.map_some] at h
      exact h⟩)
  exact ⟨u,1,v,w,Or.inr one_ne_zero,by simpa using hv,by simpa using hw⟩

end DyadicDescent
#print axioms DyadicDescent.projective_split_witness_descent

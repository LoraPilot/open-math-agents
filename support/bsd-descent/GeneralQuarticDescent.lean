import GeneralIsogenyPoint

namespace DyadicDescent
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

/-- The squareclass d is represented on the normalized model precisely when
its homogeneous quartic has a point. The first two alternatives are the
values of descent at infinity and at (0,0), respectively. -/
theorem descent_quartic_iff (a b d : K) (hd : d ≠ 0) :
    (∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧
      d*w^2=d^2*u^4+a*d*u^2*v^2+b*v^4) ↔
    (∃ t : K, t^2=d) ∨ (∃ t : K, b=d*t^2) ∨
      ∃ x y t : K, x ≠ 0 ∧ (descentModel a b).Equation x y ∧ x=d*t^2 := by
  constructor
  · rintro ⟨u,v,w,nonzero,h⟩
    by_cases hv : v=0
    · subst v
      have hu := nonzero.resolve_right (by simp)
      left
      refine ⟨w/u^2,?_⟩
      field_simp [hu]
      grind
    by_cases hu : u=0
    · subst u
      right; left
      refine ⟨w/v^2,?_⟩
      field_simp [hv]
      grind
    right; right
    refine ⟨d*(u/v)^2,d*u*w/v^3,u/v,mul_ne_zero hd (pow_ne_zero _ (div_ne_zero hu hv)),?_,rfl⟩
    rw [model_eq]
    field_simp [hv]
    grind
  · rintro (⟨t,ht⟩|⟨t,ht⟩|⟨x,y,t,hx,e,xt⟩)
    · exact ⟨1,0,t,Or.inl one_ne_zero,by simp [ht,pow_two]⟩
    · exact ⟨0,1,t,Or.inr one_ne_zero,by simp [ht]⟩
    · have hn : t ≠ 0 := fun z => hx (by simp [xt,z])
      refine ⟨t,1,y/(d*t),Or.inr one_ne_zero,?_⟩
      rw [model_eq,xt] at e
      field_simp [hd,hn]
      grind

/-- At a nonzero target abscissa, conjugating the chosen square root
translates its geometric lift by the distinguished kernel point. -/
theorem descent_conjugate_lift (a b t Y : K) (ht : t ≠ 0) (hb : b ≠ 0)
    (hd : a^2-4*b ≠ 0) (eq : Y^2=(t^2)^3-2*a*(t^2)^2+(a^2-4*b)*t^2)
    (σ : K ≃+* K) (sa : σ a=a) (sy : σ Y=Y) (st : σ t = -t) :
    let x := (t^2-a+Y/t)/2
    ∃ h : (descentModel a b).Nonsingular x (t*x),
      ∃ h' : (descentModel a b).Nonsingular (σ x) (σ (t*x)),
      WeierstrassCurve.Affine.Point.some (σ x) (σ (t*x)) h' -
        WeierstrassCurve.Affine.Point.some x (t*x) h = .some 0 0 (model_smooth a b hb hd (by ring)) := by
  intro x
  have sx : σ x = (t^2-a-Y/t)/2 := by dsimp [x]; simp [sa,sy,st,map_ofNat]; ring
  have prod : x*(σ x)=b := by rw [sx]; dsimp [x]; field_simp [ht]; grind
  have nx : x ≠ 0 := fun z => hb (by simpa [z] using prod.symm)
  have total : x+σ x=t^2-a := by rw [sx]; dsimp [x]; ring
  have h : (descentModel a b).Nonsingular x (t*x) := by
    apply model_smooth _ _ hb hd
    grind
  have h' : (descentModel a b).Nonsingular (σ x) (σ (t*x)) := by
    apply model_smooth _ _ hb hd
    rw [map_mul,st]
    grind
  refine ⟨h,h',sub_eq_iff_eq_add.mpr ?_⟩
  rw [add_comm,WeierstrassCurve.Affine.Point.add_of_X_ne nx,
    WeierstrassCurve.Affine.Point.some.injEq]
  simp [WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY,WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope,nx,descentModel,st]
  grind

/-- Over the exceptional target, the discriminant square root controls
which of the two remaining source two-torsion points is the lift. -/
theorem descent_conjugate_zero_lift (a b t : K) (hb : b ≠ 0)
    (hd : a^2-4*b ≠ 0) (ht : t^2=a^2-4*b) (σ : K ≃+* K)
    (sa : σ a=a) (st : σ t = -t) :
    let x := (t-a)/2
    ∃ h : (descentModel a b).Nonsingular x 0,
      ∃ h' : (descentModel a b).Nonsingular (σ x) 0,
      ∃ hT, descentIsogeny a b hb hd (.some x 0 h) = .some 0 0 hT ∧
        WeierstrassCurve.Affine.Point.some (σ x) 0 h' -
          WeierstrassCurve.Affine.Point.some x 0 h = .some 0 0 (model_smooth a b hb hd (by ring)) := by
  intro x
  have sx : σ x = (-t-a)/2 := by simp [x,sa,st,map_ofNat]
  have prod : x*σ x=b := by rw [sx]; dsimp [x]; linear_combination -ht/4
  have nx : x ≠ 0 := fun z => hb (by simpa [z] using prod.symm)
  have total : x+σ x = -a := by rw [sx]; dsimp [x]; ring
  have h : (descentModel a b).Nonsingular x 0 := by apply model_smooth _ _ hb hd; grind
  have h' : (descentModel a b).Nonsingular (σ x) 0 := by apply model_smooth _ _ hb hd; grind
  have ddual : (-2*a)^2-4*(a^2-4*b) ≠ 0 := by
    rw [show (-2*a)^2-4*(a^2-4*b)=16*b by ring]; exact mul_ne_zero (by norm_num) hb
  refine ⟨h,h',model_smooth _ _ hd ddual (by ring),?_,sub_eq_iff_eq_add.mpr ?_⟩
  · simp [descentIsogeny,nx]
  · rw [add_comm,WeierstrassCurve.Affine.Point.add_of_X_ne nx,
      WeierstrassCurve.Affine.Point.some.injEq]
    simp [WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY,WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope,nx,descentModel]
    grind

end DyadicDescent
#print axioms DyadicDescent.descent_quartic_iff
#print axioms DyadicDescent.descent_conjugate_lift
#print axioms DyadicDescent.descent_conjugate_zero_lift

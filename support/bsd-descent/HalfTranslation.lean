import HalfRadicals

/-! The labelled two-torsion translation corresponding to a pair of radical sign changes. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch.TwoDescent

/-- Fix the first radical and reverse the other two. In the geometric point
group this translates the half by the two-torsion point above the first root.
The order of the three roots is arbitrary. -/
theorem half_translate {L : Type*} [Field L] [CharZero L] [DecidableEq L] (W : Affine L)
    {x u v w a b c : L} (roots : TwoDivRoots W u v w) (huv : u ≠ v) (huw : u ≠ w)
    (ha : x-u=a^2) (hb : x-v=b^2) (hc : x-w=c^2)
    (hT : W.Nonsingular u (-(W.a₁*u+W.a₃)/2))
    (hQ : W.Nonsingular (halfX x a b c) (halfY W x a b c))
    (hS : W.Nonsingular (halfX x a (-b) (-c)) (halfY W x a (-b) (-c))) :
    Affine.Point.some _ _ hT + Affine.Point.some _ _ hQ = Affine.Point.some _ _ hS := by
  classical
  have nab : a+b ≠ 0 := by intro h; apply huv; linear_combination hb-ha-(a-b)*h
  have nac : a+c ≠ 0 := by intro h; apply huw; linear_combination hc-ha-(a-c)*h
  have du : halfX x a b c-u=(a+b)*(a+c) := by unfold halfX; linear_combination ha
  have ne : u ≠ halfX x a b c := fun h => mul_ne_zero nab nac (du.symm.trans (sub_eq_zero.mpr h.symm))
  have slope : W.slope u (halfX x a b c) (-(W.a₁*u+W.a₃)/2) (halfY W x a b c) =
      b+c-W.a₁/2 := by
    rw [Affine.slope_of_X_ne ne, div_eq_iff (sub_ne_zero.mpr ne)]
    unfold halfY
    linear_combination (b+c)*du
  have h₂ := roots.b₂
  unfold WeierstrassCurve.b₂ at h₂
  have sx : W.addX u (halfX x a b c) (b+c-W.a₁/2) = halfX x a (-b) (-c) := by
    unfold Affine.addX halfX
    linear_combination -h₂/4-hb-hc
  rw [Affine.Point.add_of_X_ne ne]
  apply (Affine.Point.some.injEq ..).mpr
  constructor
  · rwa [slope]
  · simp only [slope, Affine.addY, Affine.negAddY, sx, Affine.negY]
    unfold halfX halfY
    simp only [halfX]
    linear_combination -(b+c)*ha

/-- The product normalization leaves precisely the even sign changes. If a
radical is zero, the sign on that coordinate can still be chosen even. -/
theorem normalized_radical_signs {L : Type*} [Field L] [CharZero L]
    {a b c A B C : L} (ha : A^2=a^2) (hb : B^2=b^2) (hc : C^2=c^2)
    (prod : A*B*C=a*b*c) :
    (A=a ∧ B=b ∧ C=c) ∨ (A=a ∧ B= -b ∧ C= -c) ∨
    (A= -a ∧ B=b ∧ C= -c) ∨ (A= -a ∧ B= -b ∧ C=c) := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ ha with rfl|rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hb with rfl|rfl <;>
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc with rfl|rfl <;>
    simp_all <;> grind [neg_eq_self, mul_eq_zero]

/-- Evaluate the Kummer coboundary directly from the signs, over any base
field of characteristic zero. This includes the case of a zero radical. -/
theorem kummer_of_radical_signs {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero L] (E : Affine K) [DecidableEq L] (g : L ≃ₐ[K] L) {x u v w a b c : L}
    (roots : TwoDivRoots (E.baseChange L) u v w) (huv : u ≠ v) (huw : u ≠ w)
    (ha : x-u=a^2) (hb : x-v=b^2) (hc : x-w=c^2)
    (gx : g x=x) (ga : g a=a) (gb : g b= -b) (gc : g c= -c)
    (hT : (E.baseChange L).Nonsingular u (-((E.baseChange L).a₁*u+(E.baseChange L).a₃)/2))
    (hQ : (E.baseChange L).Nonsingular (halfX x a b c) (halfY (E.baseChange L) x a b c)) :
    Affine.Point.map (W' := E) g.toAlgHom (Affine.Point.some _ _ hQ) -
      Affine.Point.some _ _ hQ = Affine.Point.some _ _ hT := by
  have g₁ : g (E.baseChange L).a₁ = (E.baseChange L).a₁ := g.commutes _
  have g₃ : g (E.baseChange L).a₃ = (E.baseChange L).a₃ := g.commutes _
  have mx : g (halfX x a b c)=halfX x a (-b) (-c) := by simp [halfX,gx,ga,gb,gc]
  have my : g (halfY (E.baseChange L) x a b c)=halfY (E.baseChange L) x a (-b) (-c) := by
    simp only [halfY,map_sub,map_mul,map_add,map_div₀,map_ofNat,mx,ga,gb,gc,g₁,g₃]
  have ns := (E.baseChange_nonsingular g.toAlgHom.injective _ _).mpr hQ
  change (E.baseChange L).Nonsingular (g _) (g _) at ns
  rw [mx,my] at ns
  apply sub_eq_iff_eq_add.mpr
  rw [half_translate _ roots huv huw ha hb hc hT hQ ns, Affine.Point.map_some]
  exact (Affine.Point.some.injEq ..).mpr ⟨mx,my⟩

end DyadicDescent
#print axioms DyadicDescent.half_translate
#print axioms DyadicDescent.kummer_of_radical_signs

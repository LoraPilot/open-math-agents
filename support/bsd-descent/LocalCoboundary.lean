import QuarticCoboundary
import Mathlib.FieldTheory.Galois.Infinite

namespace IsogenyFiber
open WeierstrassCurve.Affine

theorem point_of_coboundary {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    [Algebra K L] [IsGalois K L] [DecidableEq L]
    (a r : K) (t : L) (ht : t ≠ 0) (tr : t^2 = algebraMap K L r)
    (W : WeierstrassCurve.Affine L) (hW : W = curve (algebraMap K L a))
    (act : (L ≃ₐ[K] L) → W.Point → W.Point) (zero_act : ∀ g, act g 0=0)
    (on_some : ∀ (g : L ≃ₐ[K] L) x y (h : W.Nonsingular x y) (h' : W.Nonsingular (g x) (g y)),
      act g (.some x y h) = .some _ _ h')
    (hT : W.Nonsingular 0 0) (P : W.Point)
    (H : ∀ g : L ≃ₐ[K] L, act g P - P = if g t=t then 0 else .some 0 0 hT) :
    ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ CongruentOne.cover (-4*a) r u v w := by
  classical
  subst W
  by_cases fixed : ∀ g : L ≃ₐ[K] L, g t=t
  · obtain ⟨s,hs⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed t).mpr fixed
    have E : s^2 = r := (algebraMap K L).injective (by rw [map_pow,hs,tr])
    exact ⟨1,0,s,Or.inl one_ne_zero,by simp [CongruentOne.cover,E,pow_two]⟩
  obtain ⟨g0,hn⟩ := not_forall.mp fixed
  have notfixed (eq : act g0 P=P) : False := by
    have T := H g0
    rw [eq,sub_self,if_neg hn] at T
    exact Point.some_ne_zero _ T.symm
  cases P with
  | zero => exact False.elim (notfixed (zero_act g0))
  | some x y hP =>
    have eq := (on_curve _ _ _).mp hP.1
    have fixedcoords (g : L ≃ₐ[K] L) : (curve (algebraMap K L a)).Nonsingular (g x) (g y) := by
      rw [WeierstrassCurve.Affine.nonsingular_iff',on_curve] at hP ⊢
      simp only [curve,zero_mul,add_zero,zero_sub,neg_ne_zero] at hP ⊢
      constructor
      · simpa [map_ofNat] using congrArg g eq
      · rcases hP.2 with h|h
        · left; simpa [map_ofNat] using (map_ne_zero g).mpr h
        · right; simpa [map_ofNat] using (map_ne_zero g).mpr h
    have hx : x ≠ 0 := by
      intro hx
      have hy : y=0 := by simpa [hx] using eq
      apply notfixed
      rw [on_some _ _ _ _ (fixedcoords g0)]
      congr 1 <;> simp [hx,hy]
    let m := y/x
    have yx : y=m*x := by simp [m,hx]
    have sumprod : m^2*x=x^2+algebraMap K L a := by
      dsimp [m]; field_simp [hx]; linear_combination eq
    have transform (g : L ≃ₐ[K] L) :
        (g t=t ∧ g m=m ∧ g x=x) ∨
        (g t= -t ∧ g m= -m ∧ g x=m^2-x) := by
      have gp := sub_eq_iff_eq_add.mp (H g)
      rw [on_some _ _ _ _ (fixedcoords g)] at gp
      by_cases st : g t=t
      · rw [if_pos st,zero_add] at gp
        obtain ⟨sx,sy⟩ := Point.some.inj gp
        exact Or.inl ⟨st,by simp [m,sx,sy],sx⟩
      · have neg : g t= -t := (sq_eq_sq_iff_eq_or_eq_neg.mp
            (show (g t)^2=t^2 by rw [←map_pow,tr,g.commutes])).resolve_left st
        rw [if_neg st,add_comm,Point.add_of_X_ne hx] at gp
        obtain ⟨sx,sy⟩ := Point.some.inj gp
        have sx' : g x=m^2-x := by simpa [curve,m,hx] using sx
        have sy' : g y= -m*(g x) := by
          rw [sy,sx']; simp [curve,WeierstrassCurve.Affine.addY,yx,hx]; ring
        have sm : g m= -m := by change g (y/x) = -m; simp only [map_div₀,sy']; field_simp [(map_ne_zero g).mpr hx]
        exact Or.inr ⟨neg,sm,sx'⟩
    have fu (g : L ≃ₐ[K] L) : g (m/t)=m/t := by
      rcases transform g with ⟨st,sm,_⟩|⟨st,sm,_⟩ <;> simp [st,sm]
    have fw (g : L ≃ₐ[K] L) : g ((2*x-m^2)/t)=(2*x-m^2)/t := by
      rcases transform g with ⟨st,sm,sx⟩|⟨st,sm,sx⟩ <;> simp [st,sm,sx,map_ofNat] <;> ring
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fu
    obtain ⟨w,hw⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fw
    refine ⟨u,1,w,Or.inr one_ne_zero,?_⟩
    unfold CongruentOne.cover
    apply (algebraMap K L).injective
    simp only [map_mul,map_add,map_neg,map_ofNat,map_pow,hu,hw,←tr,one_pow,mul_one]
    field_simp [ht]
    linear_combination -4*sumprod

end IsogenyFiber
#print axioms IsogenyFiber.point_of_coboundary

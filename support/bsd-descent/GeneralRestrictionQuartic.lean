import QuarticApproximation
import GeneralQuarticCoboundary
import GeneralLocalQuartic
import RestrictionDescent

namespace DyadicDescent
open scoped Classical
open WeierstrassCurve.Affine ContinuousCohomology CategoryTheory

theorem quartic_of_restriction {K V : Type} [Field K] [CharZero K] [Field V] [CharZero V] [Algebra K V]
    (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) (hr : r ≠ 0) (t : AlgebraicClosure K) (ht : t^2=algebraMap K _ r)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT)
    (res : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π _ 1 z) = 0) : ∃ u v w : V, (u ≠ 0 ∨ v ≠ 0) ∧ algebraMap K V r*w^2=(algebraMap K V r)^2*u^4-2*algebraMap K V a*algebraMap K V r*u^2*v^2+((algebraMap K V a)^2-4*algebraMap K V b)*v^4 := by
  let E := descentModel a b
  let F := AlgebraicClosure V
  let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
  obtain ⟨(P : (E.baseChange (AlgebraicClosure K)).Point),hP⟩ := DescentPrincipal.inhom_of_map_eq_zero φ z res
  obtain ⟨j0,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K V)
  let j : AlgebraicClosure K →ₐ[K] F := ⟨j0,hj⟩
  have eqm (g : F ≃ₐ[V] F) : j.comp (φ g).toAlgHom =
      (g.restrictScalars K).toAlgHom.comp j := AlgHom.ext (comm g)
  have base : E.baseChange F = descentModel (algebraMap V F (algebraMap K V a)) (algebraMap V F (algebraMap K V b)) := by
    ext <;> simp [E,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map] <;> rfl
  let T : (E.baseChange F).Nonsingular 0 0 := by
    rw [← j.map_zero]; exact (E.baseChange_nonsingular j.injective ..).mpr hT
  have tt : (j t)^2=algebraMap V F (algebraMap K V r) := by rw [←map_pow,ht]; exact hj r
  have nt : j t ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at tt; exact (map_ne_zero (algebraMap V F)).mpr ((map_ne_zero _).mpr hr) tt.symm
  have H (g : F ≃ₐ[V] F) :
      Point.map (W' := E) (g.restrictScalars K).toAlgHom (Point.map (W' := E) j P) -
      Point.map (W' := E) j P = if g (j t)=j t then 0 else Point.some 0 0 T := by
    have h := congrArg (Point.map (W' := E) j) ((hP g).symm.trans (hz (φ g)))
    change Point.map j (Point.map (W' := E) (φ g).toAlgHom P - P) = _ at h
    rw [map_sub] at h
    have e1 : Point.map (W' := E) j (Point.map (W' := E) (φ g).toAlgHom P) = Point.map (W' := E) (g.restrictScalars K).toAlgHom (Point.map (W' := E) j P) := by
      erw [Point.map_map,Point.map_map,eqm g]
    rw [e1] at h
    have equiv : (φ g).toAlgHom t=t ↔ g (j t)=j t := by
      have c : j ((φ g).toAlgHom t) = g (j t) := comm g t
      rw [← c]; exact j.injective.eq_iff.symm
    split_ifs at h ⊢ <;> simp_all [Point.map_some]
  exact quartic_of_coboundary (algebraMap K V a) (algebraMap K V b) (algebraMap K V r)
    ((map_ne_zero _).mpr hb) (by simpa [map_ofNat] using (map_ne_zero (algebraMap K V)).mpr hd)
    (j t) nt tt (E.baseChange F) base (fun g => Point.map (W' := E) (g.restrictScalars K).toAlgHom)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) T (Point.map j P) H

/-- Algebraic quartic coordinates fixed by the decomposition group trivialize the restriction. -/
theorem restriction_zero_of_fixed_quartic {K V : Type} [Field K] [CharZero K]
    [Field V] [Algebra K V] (a b r : K) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (t u v w : AlgebraicClosure K) (nt : t ≠ 0) (tr : t^2=algebraMap K _ r)
    (n : u ≠ 0 ∨ v ≠ 0)
    (H : t^2*w^2=(t^2)^2*u^4-2*algebraMap K _ a*t^2*u^2*v^2+
      ((algebraMap K _ a)^2-4*algebraMap K _ b)*v^4)
    (fixed : ∀ g : Field.absoluteGaloisGroup V,
      let σ := Field.absoluteGaloisGroup.map (algebraMap K V) g
      σ.toAlgHom u = u ∧ σ.toAlgHom v = v ∧ σ.toAlgHom w = w)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π _ 1 z) = 0 := by
  let E := descentModel a b
  let j := algebraMap K (AlgebraicClosure K)
  let φ := Field.absoluteGaloisGroup.map (algebraMap K V)
  have base : E.baseChange (AlgebraicClosure K) = descentModel (j a) (j b) := by
    ext <;> simp [E,j,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  obtain ⟨_,P,hP⟩ := general_quartic_coboundary _ (j a) (j b) t u v w
    ((map_ne_zero j).mpr hb) (by simpa [j,map_ofNat] using (map_ne_zero j).mpr hd)
    nt base n H (fun g => (φ g).toRingEquiv)
    (fun g => Point.map (W' := E) (φ g).toAlgHom)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun g => by
      obtain ⟨hu,hv,hw⟩ := fixed g
      refine ⟨(φ g).commutes _,(φ g).commutes _,hu,hv,hw,?_⟩
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [←map_pow,tr]; exact (φ g).commutes _)
  rw [DescentPrincipal.map_π]
  apply DescentPrincipal.π_eq_zero_of_inhom _ P
  intro g
  rw [DescentPrincipal.inhom_cocyclesMap]
  exact (hz (φ g)).trans (hP g).symm

/-- A local square root of a base-field value lifts to a decomposition-fixed root. -/
theorem fixed_root_of_local_square {K V : Type} [Field K] [Field V] [Algebra K V]
    (d : K) (w : V) (hw : w^2 = algebraMap K V d) :
    ∃ x : AlgebraicClosure K, x^2 = algebraMap K _ d ∧
      ∀ g : Field.absoluteGaloisGroup V,
        (Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom x = x := by
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K V)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) d)
    (n := 2) (by decide)
  have eq : (j x)^2 = (algebraMap V (AlgebraicClosure V) w)^2 := by
    rw [←map_pow,hx,hj,←map_pow,hw]
  refine ⟨x,hx,fun g => j.injective ?_⟩
  rw [comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
  · rw [h]; exact g.commutes _
  · rw [h,map_neg]; exact congrArg Neg.neg (g.commutes w)

/-- A local root of a nonzero base polynomial lifts to a root fixed by the local action. -/
theorem fixed_root_of_local_polynomial {K V : Type} [Field K] [Field V] [Algebra K V]
    (p : Polynomial K) (hp : p ≠ 0) (w : V) (hw : p.aeval w = 0) :
    ∃ x : AlgebraicClosure K, p.aeval x = 0 ∧ ∀ g : Field.absoluteGaloisGroup V,
      (Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom x = x := by
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K V)
  let q := p.map (algebraMap K (AlgebraicClosure K))
  have eq : q.map j = (p.map (algebraMap K V)).map (algebraMap V (AlgebraicClosure V)) := by
    unfold q; rw [Polynomial.map_map,Polynomial.map_map]
    exact congrArg (fun f => p.map f) (RingHom.ext hj)
  have root : (q.map j).IsRoot (algebraMap V (AlgebraicClosure V) w) := by
    rw [eq,Polynomial.IsRoot,Polynomial.eval_map_apply,Polynomial.eval_map_algebraMap,hw,map_zero]
  obtain ⟨x,hx⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot (Polynomial.map_ne_zero hp) root
  refine ⟨x,j.injective ?_,fun g => j.injective ?_⟩
  · rw [←Polynomial.eval_map_algebraMap]
    change j (q.eval x) = j 0
    rw [←Polynomial.eval_map_apply,hx,map_zero]; exact root
  · rw [comm,hx]; exact g.commutes _

open Polynomial in
theorem fixed_quartic_branch_point {K V : Type} [Field K] [Field V] [Algebra K V]
    (a b r : K) (hr : r ≠ 0) (hd : a^2-4*b ≠ 0) (u v : V) (n : u ≠ 0 ∨ v ≠ 0)
    (H : (algebraMap K V r)^2*u^4-2*algebraMap K V a*algebraMap K V r*u^2*v^2+
      ((algebraMap K V a)^2-4*algebraMap K V b)*v^4 = 0) :
    ∃ x : AlgebraicClosure K,
      (algebraMap K _ r)^2*x^4-2*algebraMap K _ a*algebraMap K _ r*x^2+
        ((algebraMap K _ a)^2-4*algebraMap K _ b) = 0 ∧
      ∀ g : Field.absoluteGaloisGroup V,
        (Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom x = x := by
  have hv : v ≠ 0 := by
    rintro rfl
    simp [(map_ne_zero (algebraMap K V)).mpr hr] at H
    simp [H] at n
  let p : Polynomial K := C (r^2)*X^4-C (2*a*r)*X^2+C (a^2-4*b)
  have hp : p ≠ 0 := by
    intro h
    have e := congrArg (eval (0 : K)) h
    simp [p,hd] at e
  have root : p.aeval (u/v) = 0 := by
    simp [p,map_ofNat]
    field_simp [hv]
    linear_combination H
  obtain ⟨x,hx,fix⟩ := fixed_root_of_local_polynomial p hp (u/v) root
  exact ⟨x,by simpa [p,map_ofNat] using hx,fix⟩

theorem restriction_zero_of_local_quartic {K V : Type} [Field K] [CharZero K]
    [NontriviallyNormedField V] [CompleteSpace V] [CharZero V] [Algebra K V]
    (dense : DenseRange (algebraMap K V)) (a b r : K) (hb : b ≠ 0)
    (hd : a^2-4*b ≠ 0) (hr : r ≠ 0) (t : AlgebraicClosure K) (nt : t ≠ 0)
    (tr : t^2=algebraMap K _ r)
    (z : cocycles (descentModel a b).galoisRepresentation 1)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hz : ∀ σ : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z σ =
      if σ.toAlgHom t=t then 0 else Point.some 0 0 hT)
    (u v w : V) (n : u ≠ 0 ∨ v ≠ 0)
    (H : algebraMap K V r*w^2=(algebraMap K V r)^2*u^4-2*algebraMap K V a*
      algebraMap K V r*u^2*v^2+((algebraMap K V a)^2-4*algebraMap K V b)*v^4) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V))
      (𝟙 _) 1).hom (π _ 1 z) = 0 := by
  by_cases hw : w = 0
  · obtain ⟨x,hx,fix⟩ := fixed_quartic_branch_point a b r hr hd u v n (by simpa [hw] using H.symm)
    apply restriction_zero_of_fixed_quartic a b r hb hd t x 1 0 nt tr
      (Or.inr one_ne_zero) _ _ z hT hz
    · simpa [tr] using hx.symm
    · intro g; exact ⟨fix g,map_one _,map_zero _⟩
  obtain ⟨U,V',s,ns,eq⟩ := approximate_quartic_square dense a b r hr u v w hw H
  let d := (r^2*U^4-2*a*r*U^2*V'^2+(a^2-4*b)*V'^4)/r
  have hd' : s^2 = algebraMap K V d := by
    simp only [d,map_div₀,map_add,map_sub,map_mul,map_pow,map_ofNat]
    exact (eq_div_iff ((map_ne_zero _).mpr hr)).mpr (by simpa [mul_comm] using eq)
  obtain ⟨x,hx,fix⟩ := fixed_root_of_local_square d s hd'
  let j := algebraMap K (AlgebraicClosure K)
  apply restriction_zero_of_fixed_quartic a b r hb hd t (j U) (j V') x nt tr _ _ _ z hT hz
  · by_contra! h
    obtain ⟨hU,hV⟩ := h
    have h1 : U = 0 := (map_eq_zero j).mp hU
    have h2 : V' = 0 := (map_eq_zero j).mp hV
    simp [h1,h2,ns,(map_ne_zero (algebraMap K V)).mpr hr] at eq
  · rw [tr,hx]
    have h : r*d = r^2*U^4-2*a*r*U^2*V'^2+(a^2-4*b)*V'^4 := by unfold d; field_simp
    simpa [j,map_ofNat] using congrArg j h
  · intro g
    exact ⟨(Field.absoluteGaloisGroup.map (algebraMap K V) g).commutes _,
      (Field.absoluteGaloisGroup.map (algebraMap K V) g).commutes _,fix g⟩

end DyadicDescent
#print axioms DyadicDescent.quartic_of_restriction
#print axioms DyadicDescent.restriction_zero_of_fixed_quartic
#print axioms DyadicDescent.fixed_root_of_local_square
#print axioms DyadicDescent.fixed_root_of_local_polynomial
#print axioms DyadicDescent.fixed_quartic_branch_point
#print axioms DyadicDescent.restriction_zero_of_local_quartic

import GeneralRestrictionQuartic
import Mathlib.FieldTheory.AlgebraicClosure

namespace DyadicDescent

/-- One restriction embedding simultaneously lifts every algebraic local coordinate. -/
theorem compatible_local_algebraic_lifts {K V : Type} [Field K] [Field V] [Algebra K V] :
    ∃ j : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ k : K, j (algebraMap K _ k) = algebraMap V _ (algebraMap K V k)) ∧
      (∀ (g : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        j ((Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom x) = g.toAlgHom (j x)) ∧
      ∀ w : V, IsAlgebraic K w → ∃ x : AlgebraicClosure K,
        j x = algebraMap V _ w ∧ ∀ g : Field.absoluteGaloisGroup V,
          (Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom x = x := by
  obtain ⟨j,hj,comm⟩ := IsogenyFiber.restriction_embedding (algebraMap K V)
  refine ⟨j,hj,comm,?_⟩
  rintro w ⟨p,hp,hw⟩
  let q := p.map (algebraMap K (AlgebraicClosure K))
  have eq : q.map j = (p.map (algebraMap K V)).map (algebraMap V (AlgebraicClosure V)) := by
    unfold q
    rw [Polynomial.map_map,Polynomial.map_map]
    exact congrArg (fun f => p.map f) (RingHom.ext hj)
  have root : (q.map j).IsRoot (algebraMap V (AlgebraicClosure V) w) := by
    rw [eq,Polynomial.IsRoot,Polynomial.eval_map_apply,Polynomial.eval_map_algebraMap,hw,map_zero]
  obtain ⟨x,hx⟩ := (IsAlgClosed.splits q).mem_range_of_isRoot (Polynomial.map_ne_zero hp) root
  refine ⟨x,hx,fun g => j.injective ?_⟩
  rw [comm,hx]
  exact g.toAlgHom.commutes _

/-- All algebraic local coordinates lift by one ring homomorphism fixed by the decomposition group. -/
theorem fixed_relative_closure_embedding {K V : Type} [Field K] [Field V] [Algebra K V] :
    ∃ f : algebraicClosure K V →+* AlgebraicClosure K,
      (∀ k : K, f (algebraMap K _ k) = algebraMap K _ k) ∧
      ∀ (g : Field.absoluteGaloisGroup V) (x : algebraicClosure K V),
        (Field.absoluteGaloisGroup.map (algebraMap K V) g).toAlgHom (f x) = f x := by
  obtain ⟨j,hj,_,lift⟩ := compatible_local_algebraic_lifts (K := K) (V := V)
  have lifts (x : algebraicClosure K V) := lift x (mem_algebraicClosure_iff.mp x.property)
  let f (x : algebraicClosure K V) := (lifts x).choose
  have image (x : algebraicClosure K V) : j (f x) = algebraMap V _ (x : V) :=
    (lifts x).choose_spec.1
  let F : algebraicClosure K V →+* AlgebraicClosure K :=
    { toFun := f
      map_zero' := j.injective (by rw [image,map_zero]; simp)
      map_one' := j.injective (by rw [image,map_one]; simp)
      map_mul' := fun x y => j.injective (by rw [image,map_mul,image,image]; simp)
      map_add' := fun x y => j.injective (by rw [image,map_add,image,image]; simp) }
  refine ⟨F,fun k => j.injective ?_,fun g x => (lifts x).choose_spec.2 g⟩
  change j (f _) = _
  rw [image,hj]; rfl

end DyadicDescent
#print axioms DyadicDescent.fixed_relative_closure_embedding

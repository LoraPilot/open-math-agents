import TwoDivisionTest

/-! The restriction of a nonprincipal residual cocycle detects all three
nonzero two-torsion values if the Galois action is transitive on them. -/

namespace DyadicDescent
open WeierstrassCurve
open scoped Classical
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem residual_image_of_transitive (E : Affine ℚ) [E.IsElliptic] (c : G → X E)
    (tors : ∀ g, (2 : ℕ) • c g=0)
    (mul : ∀ g h, c (g*h)=c g+(X E).ρ g (c h))
    (nonprincipal : ¬ ∃ Q : X E, ∀ g, c g=(X E).ρ g Q-Q)
    (trans : ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T) :
    ∀ T : X E, (2 : ℕ) • T=0 → ∃ k : G, FixesTwoTorsion E k ∧ c k=T := by
  have act (g h : G) (P : X E) : (X E).ρ (g*h) P=(X E).ρ g ((X E).ρ h P) := by
    rw [map_mul]; rfl
  have one (P : X E) : (X E).ρ 1 P=P := by rw [map_one]; rfl
  have c1 : c 1=0 := by
    have h := mul 1 1
    rw [one_mul,one] at h
    exact add_eq_left.mp h.symm
  obtain ⟨k,hk,nz⟩ : ∃ k : G, FixesTwoTorsion E k ∧ c k≠0 := by
    by_contra! h
    obtain ⟨Q,_,hq⟩ := two_division_field_detects E c tors mul h
    exact nonprincipal ⟨Q,hq⟩
  intro T hT
  by_cases zero : T=0
  · exact ⟨1,fun P _ => one P,c1.trans zero.symm⟩
  obtain ⟨g,hg⟩ := trans _ _ (tors k) nz hT zero
  let j := g*k*g⁻¹
  have fixed : FixesTwoTorsion E j := by
    intro P hp
    have ht : (2 : ℕ) • (X E).ρ g⁻¹ P=0 := by rw [← map_nsmul,hp,map_zero]
    rw [show j=g*k*g⁻¹ from rfl,act,act,hk _ ht,← act,mul_inv_cancel,one]
  refine ⟨j,fixed,?_⟩
  have eq := congrArg c (show j*g=g*k by simp [j])
  rw [mul j g,mul g k,fixed _ (tors g),hg] at eq
  exact add_right_cancel (eq.trans (add_comm _ _))

/-- An irreducible monic polynomial containing all three division roots
supplies the transitivity hypothesis directly, including for a nonsplit cubic. -/
theorem transitive_of_irreducible_roots (E : Affine ℚ)
    {u v w : AlgebraicClosure ℚ} (roots : BSDResearch.TwoDescent.TwoDivRoots
      (E.baseChange (AlgebraicClosure ℚ)) u v w)
    (f : Polynomial ℚ) (irr : Irreducible f) (monic : f.Monic)
    (hu : Polynomial.aeval u f=0) (hv : Polynomial.aeval v f=0) (hw : Polynomial.aeval w f=0) :
    ∀ P T : X E, (2 : ℕ) • P=0 → P≠0 → (2 : ℕ) • T=0 → T≠0 →
      ∃ g : G, (X E).ρ g P=T := by
  let alg (K : Type) [Field K] : Algebra.IsAlgebraic K (AlgebraicClosure K) := inferInstance
  let normal (K : Type) [Field K] : Normal K (AlgebraicClosure K) := inferInstance
  let : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := alg ℚ
  let : Normal ℚ (AlgebraicClosure ℚ) := normal ℚ
  intro P T hp np ht nt
  obtain ⟨x,y,h,rfl,hx,hy⟩ := (BSDResearch.TwoDescent.two_torsion_cases roots two_ne_zero P hp).resolve_left np
  obtain ⟨t,z,h',rfl,ht',hz⟩ := (BSDResearch.TwoDescent.two_torsion_cases roots two_ne_zero T ht).resolve_left nt
  have ev (a) (h : a=u ∨ a=v ∨ a=w) : Polynomial.aeval a f=0 := by
    rcases h with rfl|rfl|rfl <;> assumption
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic t)
    (x := x) (by rw [← minpoly.eq_of_irreducible_of_monic irr (ev t ht') monic]; exact ev x hx)
  refine ⟨g,?_⟩
  change Affine.Point.map (W' := E) g.toAlgHom (.some _ _ h) = .some _ _ h'
  rw [Affine.Point.map_some]
  apply (Affine.Point.some.injEq ..).mpr
  refine ⟨hg,?_⟩
  have e := congrArg g hy
  have fix₁ : g (E.baseChange (AlgebraicClosure ℚ)).a₁ = (E.baseChange (AlgebraicClosure ℚ)).a₁ := g.commutes E.a₁
  have fix₃ : g (E.baseChange (AlgebraicClosure ℚ)).a₃ = (E.baseChange (AlgebraicClosure ℚ)).a₃ := g.commutes E.a₃
  simp only [map_add,map_mul,map_ofNat,map_zero,fix₁,fix₃,hg] at e
  change g y=z
  linear_combination (e-hz)/2

end DyadicDescent
#print axioms DyadicDescent.residual_image_of_transitive
#print axioms DyadicDescent.transitive_of_irreducible_roots

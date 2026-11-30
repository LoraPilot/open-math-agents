import PersistentRadical
import HalfTranslation

/-! A rational Kummer tower with unbounded raw evaluations over the
two-division field. Every level is a global coboundary. -/

namespace DyadicDescent
open WeierstrassCurve BSDResearch BSDResearch.TwoDescent
open scoped Classical
private abbrev C := AlgebraicClosure ℚ
private abbrev E := IsogenyFiber.curve (-1 : ℚ)
private noncomputable abbrev X := E.galoisRepresentation

private theorem closure_galois (K : Type*) [Field K] [NumberField K] :
    IsGalois K (AlgebraicClosure K) := IsGalois.mk

/-- On y²=x³−x the rational point (0,0) already produces global
coboundaries with exact evaluation order 2^(n+1) at a single automorphism
fixing all two-torsion. Thus that growth alone cannot obstruct stabilization. -/
theorem principal_growth_example :
    ∃ (g : Field.absoluteGaloisGroup ℚ) (Q : ℕ → X),
      FixesTwoTorsion E g ∧ (∀ n, 2 • Q (n+1)=Q n) ∧
      (∀ τ : Field.absoluteGaloisGroup ℚ, X.ρ τ (2 • Q 0)=2 • Q 0) ∧
      ∀ n, addOrderOf (X.ρ g (Q n)-Q n)=2^(n+1) := by
  let : IsGalois ℚ C := closure_galois ℚ
  let : E.IsElliptic := ⟨by norm_num [E,IsogenyFiber.curve,WeierstrassCurve.Δ,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]⟩
  let W := E.baseChange C
  have roots : TwoDivRoots W 0 1 (-1) := by
    constructor <;> norm_num [W,E,IsogenyFiber.curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:C) two_pos
  have ng : ¬ ∀ g : C ≃ₐ[ℚ] C, g i=i := by
    intro fix
    obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed i).mpr fix
    have h : r^2 = -1 := (algebraMap ℚ C).injective (by rw [map_pow,hr,hi,map_neg,map_one])
    nlinarith [sq_nonneg r]
  obtain ⟨g,hg⟩ := not_forall.mp ng
  obtain ⟨y,ns,hy,tor⟩ := exists_two_torsion roots two_ne_zero (e := 0) (Or.inl rfl)
  obtain ⟨hq,double⟩ := exists_half roots two_ne_zero (by norm_num) (by norm_num) (by norm_num)
    ns (s₁ := 0) (s₂ := i) (s₃ := 1) (by ring) (by simpa using hi) (by ring) (by simpa using hy)
  let q : X := Affine.Point.some _ _ hq
  have xd : halfX 0 0 i 1=i := by simp [halfX]
  have nz : X.ρ g q-q ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    change Affine.Point.map (W' := E) g.toAlgHom (.some _ _ hq) = .some _ _ hq at eq
    rw [Affine.Point.map_some] at eq
    exact hg (by simpa only [xd,AlgEquiv.coe_toAlgHom] using (Affine.Point.some.inj eq).1)
  have fix (τ : Field.absoluteGaloisGroup ℚ) : FixesTwoTorsion E τ :=
    torsion_fixed E roots two_ne_zero τ.toAlgHom (map_zero _) (map_one _) ((map_neg τ.toAlgHom 1).trans (congrArg Neg.neg (map_one τ.toAlgHom)))
  have fq (τ : Field.absoluteGaloisGroup ℚ) : X.ρ τ (2 • q)=2 • q := by
    rw [show (2:ℕ) • q = Affine.Point.some _ _ ns from double]
    exact fix τ _ tor
  let half (P : X) := (geometric_half E P).choose
  let Q : ℕ → X := Nat.rec q (fun _ P => half P)
  have step (n : ℕ) : 2 • Q (n+1)=Q n := by
    simpa only [two_nsmul] using (geometric_half E (Q n)).choose_spec
  refine ⟨g,Q,fix g,step,fq,?_⟩
  apply TowerSplitting.level_order _ nz
  · rw [nsmul_sub,← map_nsmul]; exact sub_eq_zero.mpr (fq g)
  · intro n
    rw [nsmul_sub,← map_nsmul,step]
end DyadicDescent
#print axioms DyadicDescent.principal_growth_example

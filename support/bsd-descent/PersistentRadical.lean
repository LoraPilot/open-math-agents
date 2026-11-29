import TwoDivisionTest
import TowerSplitting

/-! A hypothetical non-stabilizing tower determines a fixed non-square over the
two-division field whose valuations are even at the good primes. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology NumberField IsDedekindDomain
open BSDResearch BSDResearch.TwoDescent
open scoped Classical
private abbrev G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
private abbrev C := AlgebraicClosure ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

local instance (u v w : C) : NumberField (divField (K := ℚ) u v w) := NumberField.of_module_finite ℚ _

theorem fixes_division_field_iff (E : Affine ℚ) [E.IsElliptic] {u v w : C}
    (roots : TwoDivRoots (E.baseChange C) u v w) (g : G) :
    g ∈ (divField (K := ℚ) u v w).fixingSubgroup ↔ FixesTwoTorsion E g := by
  constructor
  · intro hg P hP
    have fix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg
    exact torsion_fixed E roots two_ne_zero g.toAlgHom (fix u mem_divField₁)
      (fix v mem_divField₂) (fix w mem_divField₃) P hP
  · intro fixed
    have he (e : C) (h : e=u ∨ e=v ∨ e=w) : g e=e := by
      obtain ⟨y,hy,_,tor⟩ := exists_two_torsion roots two_ne_zero h
      have eq := fixed (Affine.Point.some e y hy) tor
      change Affine.Point.map (W' := E) g.toAlgHom (.some e y hy) = .some e y hy at eq
      rw [Affine.Point.map_some] at eq
      exact (Affine.Point.some.inj eq).1
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    have sub : divField (K := ℚ) u v w ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      have eq := he a ha
      apply (IntermediateField.mem_fixedField_iff ..).mpr
      intro τ hτ
      have hg : g ∈ MulAction.stabilizer G a := eq
      exact (Subgroup.zpowers_le.mpr hg) hτ
    exact (IntermediateField.mem_fixedField_iff ..).mp (sub hx) g (Subgroup.mem_zpowers _)

/-- The same automorphism detects all levels, with exact order doubling at each
step. Its quadratic radical has nontrivial squareclass in the two-division field. -/
theorem tower_persistent_radical (E : Affine ℚ) [E.IsElliptic] {u v w : C}
    (roots : TwoDivRoots (E.baseChange C) u v w)
    (s : ℕ → E.tateShafarevich) (nonzero : s 0 ≠ 0) (bot : 2 • s 0=0)
    (step : ∀ n, 2 • s (n+1)=s n) :
    ∃ (z : ℕ → cocycles (X E) 1) (σ : G) (t : C) (a : divField (K := ℚ) u v w) (ha : a ≠ 0),
      (∀ n, π _ 1 (z n)=(s n).val) ∧ σ ∈ (divField (K := ℚ) u v w).fixingSubgroup ∧
      (a : C)=t^2 ∧ σ t = -t ∧ ¬ IsSquare a ∧
      (∀ q : HeightOneSpectrum (𝓞 (divField (K := ℚ) u v w)), GoodPrime E _ q →
        (2 : ℤ) ∣ Multiplicative.toAdd (q.valuationOfNeZero (Units.mk0 a ha))) ∧
      ∀ n, addOrderOf (DescentPrincipal.inhom _ (z n) σ) = 2^(n+1) := by
  obtain ⟨z,rep,compat,tors⟩ := compatible_representatives E (geometric_half E) s bot step
  let c := DescentPrincipal.inhom _ (z 0)
  have ht (g : G) : (2 : ℕ) • c g=0 := tors 0 g
  have ex : ∃ σ : G, FixesTwoTorsion E σ ∧ c σ ≠ 0 := by
    by_contra! h
    obtain ⟨P,_,hP⟩ := two_division_field_detects E c ht (DescentPrincipal.inhom_mul _) h
    exact nonzero (Subtype.ext ((rep 0).symm.trans (DescentPrincipal.π_eq_zero_of_inhom _ P hP)))
  obtain ⟨σ,fix,ne⟩ := ex
  have hσ := (fixes_division_field_iff E roots σ).mpr fix
  let d := BSDResearch.ShaBridge.toCocycle E (z 0) (by change π _ 1 (z 0) ∈ _; rw [rep]; exact (s 0).property)
  have hd (g : G) : (2 : ℕ) • d.val g=0 := ht g
  have huv : u≠v := by
    rintro rfl
    have hΔ := E.isUnit_Δ.ne_zero
    have zero : (E.baseChange C).Δ=0 := by rw [roots.Δ_eq]; ring
    rw [bc_Δ] at zero
    exact hΔ ((map_eq_zero _).mp zero)
  obtain ⟨t,nt,sq,flip,fix_t⟩ := exists_descent_radical roots huv d hd σ hσ ne
  let a : divField (K := ℚ) u v w := ⟨t^2,sq⟩
  have ha : a≠0 := fun h => pow_ne_zero 2 nt (congrArg Subtype.val h)
  let : Normal ℚ (divField (K := ℚ) u v w) := divField_normal roots
  have hgal : IsGalois ℚ (divField (K := ℚ) u v w) := IsGalois.mk
  refine ⟨z,σ,t,a,ha,rep,hσ,rfl,flip,?_,?_,?_⟩
  · rintro ⟨b,hb⟩
    have eq : t^2=(b : C)^2 := by simpa only [a, IntermediateField.coe_mul,pow_two] using congrArg Subtype.val hb
    have bfix : σ (b : C) = (b : C) := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ b.property
    have tf : σ t=t := by rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with h|h <;> simp [h,bfix]
    exact (neg_ne_self.mpr nt) (flip.symm.trans tf)
  · exact @radical_even ℚ _ _ E u v w _ roots (divField (K := ℚ) u v w) _ hgal mem_divField₁ mem_divField₂ mem_divField₃ d hd t a rfl ha fix_t
  · exact TowerSplitting.level_order (fun n => DescentPrincipal.inhom _ (z n) σ) ne (ht _) (fun n => compat n σ)

end DyadicDescent
#print axioms DyadicDescent.tower_persistent_radical

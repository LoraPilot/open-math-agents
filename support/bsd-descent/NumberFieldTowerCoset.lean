import NumberFieldTowerDetection
import Mathlib.FieldTheory.Galois.Profinite

/-! One coset in a finite Galois quotient detects all levels of a Sha tower. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology CategoryTheory
open scoped Classical Topology

theorem numberField_tower_coset {K : Type} [Field K] [NumberField K]
    (E : Affine K) [E.IsElliptic] (s : ℕ → E.tateShafarevich)
    (nz : s 0 ≠ 0) (two : 2 • s 0 = 0) (half : ∀ i, 2 • s (i+1) = s i) :
    ∃ (z : ℕ → cocycles E.galoisRepresentation 1) (σ : Field.absoluteGaloisGroup K)
      (N : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K N ∧ Normal K N ∧
      (∀ i, π _ 1 (z i) = (s i).val) ∧
      ∀ h : Field.absoluteGaloisGroup K, h ∈ N.fixingSubgroup →
        (∀ P : E.galoisRepresentation, (2 : ℕ) • P = 0 → E.galoisRepresentation.ρ (σ*h) P = P) ∧
        ∀ i,
        addOrderOf (DescentPrincipal.inhom _ (z i) (σ*h)) = 2^(i+1) := by
  obtain ⟨z,σ,rep,fix,compat,order⟩ := numberField_tower_detection E s nz two half
  let c := DescentPrincipal.inhom _ (z 0)
  have D : DiscreteTopology E.galoisRepresentation := ⟨rfl⟩
  let U := c ⁻¹' ({0} : Set E.galoisRepresentation)
  have op : IsOpen U := (isOpen_discrete _).preimage (DescentPrincipal.continuous_inhom _)
  have one : (1 : Field.absoluteGaloisGroup K) ∈ U := by
    change c 1 = 0
    have H := DescentPrincipal.inhom_mul (z 0) 1 1
    simpa [c] using H
  let T := {P : E.galoisRepresentation // (2 : ℕ) • P = 0}
  obtain ⟨a,b,d,roots⟩ := BSDResearch.exists_twoDivRoots E (A := AlgebraicClosure K) two_ne_zero
  have : Finite T := Set.finite_coe_iff.mpr (BSDResearch.finite_two_torsion roots two_ne_zero)
  let V := ⋂ P : T, {g : Field.absoluteGaloisGroup K | E.galoisRepresentation.ρ g P.val = P.val}
  have vo : IsOpen V := isOpen_iInter_of_finite fun P =>
    (isOpen_discrete ({P.val} : Set E.galoisRepresentation)).preimage (IsogenyFiber.orbit_continuous E P.val)
  have vi : (1 : Field.absoluteGaloisGroup K) ∈ V := Set.mem_iInter.mpr (fun P => by simp)
  obtain ⟨N,fin,normal,sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ (U ∩ V)).mp ((op.inter vo).mem_nhds ⟨one,vi⟩)
  refine ⟨z,σ,N,fin,normal,rep,?_⟩
  intro h hh
  constructor
  · intro P hp
    have hp' : E.galoisRepresentation.ρ h P = P := Set.mem_iInter.mp (sub hh).2 ⟨P,hp⟩
    rw [map_mul]; change E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ h P) = P
    rw [hp',fix P hp]
  have eq : c (σ*h) = c σ := by
    change DescentPrincipal.inhom _ (z 0) (σ*h) = _
    rw [DescentPrincipal.inhom_mul,show DescentPrincipal.inhom _ (z 0) h = 0 from (sub hh).1,map_zero,add_zero]
  have ord : addOrderOf (c (σ*h)) = 2 := eq ▸ order 0
  apply TowerSplitting.level_order (fun i => DescentPrincipal.inhom _ (z i) (σ*h))
  · intro hn
    change c (σ*h) = 0 at hn
    simp [hn] at ord
  · exact ord ▸ addOrderOf_nsmul_eq_zero _
  · exact fun i => compat i _

/-- At a detecting element fixing two-torsion, a local Kummer witness at
any depth gives a fixed point which has no fixed half. -/
theorem detecting_kummer_point_has_no_fixed_half {A : Type*} [AddCommGroup A]
    (F : A →+ A) (fix : ∀ T : A, (2 : ℕ) • T = 0 → F T = T) (n : ℕ) (Q : A)
    (ord : addOrderOf (F Q - Q) = 2^(n+1)) :
    F ((2^(n+1) : ℕ) • Q) = (2^(n+1) : ℕ) • Q ∧
    ¬ ∃ R : A, F R = R ∧ 2 • R = (2^(n+1) : ℕ) • Q := by
  constructor
  · rw [map_nsmul,←sub_eq_zero,←nsmul_sub,←ord]
    exact addOrderOf_nsmul_eq_zero _
  rintro ⟨R,fixed,half⟩
  let T := (2^n : ℕ) • Q - R
  have two : (2 : ℕ) • T = 0 := by
    simp only [T,nsmul_sub,←mul_smul,←pow_succ',half,sub_self]
  have equal := fix T two
  simp only [T,map_sub,map_nsmul,fixed,sub_left_inj] at equal
  have dvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show (2^n : ℕ) • (F Q-Q) = 0 by rw [nsmul_sub,equal,sub_self])
  rw [ord] at dvd
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) (by rw [pow_succ]; omega)) dvd


theorem detecting_local_kummer_witness {K V : Type} [Field K] [NumberField K]
    [Field V] [Algebra K V] (E : Affine K) (z : cocycles E.galoisRepresentation 1)
    (τ : Field.absoluteGaloisGroup V) (n : ℕ) :
    let r := Field.absoluteGaloisGroup.map (algebraMap K V)
    let X := E.galoisRepresentation
    (ContinuousCohomology.map r (𝟙 _) 1).hom (π X 1 z) = 0 →
    (∀ T : X, (2 : ℕ) • T = 0 → X.ρ (r τ) T = T) →
    addOrderOf (DescentPrincipal.inhom X z (r τ)) = 2^(n+1) →
    ∃ Q : X, (∀ g, DescentPrincipal.inhom X z (r g) = X.ρ (r g) Q-Q) ∧
      X.ρ (r τ) ((2^(n+1) : ℕ) • Q) = (2^(n+1) : ℕ) • Q ∧
      ¬ ∃ R : X, X.ρ (r τ) R = R ∧ 2 • R = (2^(n+1) : ℕ) • Q := by
  intro r X loc fix order
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero r z loc
  rw [hQ τ] at order
  exact ⟨Q,hQ,detecting_kummer_point_has_no_fixed_half
    ((X.ρ (r τ)).toLinearMap.toAddMonoidHom) fix n Q order⟩

end DyadicDescent
#print axioms DyadicDescent.numberField_tower_coset
#print axioms DyadicDescent.detecting_kummer_point_has_no_fixed_half
#print axioms DyadicDescent.detecting_local_kummer_witness

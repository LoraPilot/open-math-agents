import UniversalDescent

/-! A bounded coefficient relation on the torsion kernel annihilates the registered cohomology class. -/

namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology
private abbrev G := Field.absoluteGaloisGroup ℚ
private noncomputable abbrev X (E : Affine ℚ) := E.galoisRepresentation

theorem coefficient_relation_kills_class (E : Affine ℚ) (scalar : HasScalar17 E)
    (m D : ℕ) (z : cocycles (X E) 1) (tors : ∀ g, (2^(m+1) : ℕ) • DescentPrincipal.inhom _ z g=0)
    {ι : Type*} [Fintype ι] (Q : ι → X E) (a : ι → ℕ)
    (rat : ∀ i (g : G), (X E).ρ g ((2^(m+1) : ℕ) • Q i)=(2^(m+1) : ℕ) • Q i)
    (rel : ∀ k : G, (∀ P : X E, (2^(m+1) : ℕ) • P=0 → (X E).ρ k P=P) →
      D • DescentPrincipal.inhom _ z k=∑ i, a i • ((X E).ρ k (Q i)-Q i)) :
    (16*D : ℕ) • π (X E) 1 z=0 := by
  let W := ∑ i, a i • Q i
  let Z := D • z
  let c := DescentPrincipal.inhom (X E) Z
  obtain ⟨s,hs⟩ := scalar
  have scaled (g : G) : c g=D • DescentPrincipal.inhom _ z g := by
    unfold c Z DescentPrincipal.inhom; rw [map_nsmul]; rfl
  have principal : ∃ P : X E, ∀ g, (16 : ℕ) • c g=(X E).ρ g P-P := by
    by_contra no
    obtain ⟨g,bad⟩ := growth_modulo_global_division (X E) c (2^(m+1)) 1 16
      (DescentPrincipal.inhom_mul Z) (fun g => by rw [scaled,smul_comm,tors,smul_zero])
      s (hs m) (by simpa using no) W (fun g => by
        simp only [W,Finset.smul_sum,map_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [smul_comm (2^(m+1)) (a i),map_nsmul,rat])
    let k := (g*s)⁻¹*(s*g)
    have h := rel k (commutator_fixes_torsion (X E) _ 16 g s (hs m))
    have corr : (X E).ρ k W-W=∑ i, a i • ((X E).ρ k (Q i)-Q i) := by
      simp [W,map_sum,map_nsmul,nsmul_sub,Finset.sum_sub_distrib]
    exact bad (by change 1 • (c k-((X E).ρ k W-W))=0; rw [one_smul,scaled,h,corr,sub_self])
  obtain ⟨P,hP⟩ := principal
  rw [mul_smul,← map_nsmul,← map_nsmul]
  apply DescentPrincipal.π_eq_zero_of_inhom _ P
  intro g
  change DescentPrincipal.inhom _ ((16 : ℕ) • Z) g=_
  unfold DescentPrincipal.inhom
  rw [map_nsmul]
  exact hP g

end DyadicDescent
#print axioms DyadicDescent.coefficient_relation_kills_class

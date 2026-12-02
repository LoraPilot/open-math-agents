import CosetTransferCocycle

namespace DyadicDescent
open scoped BigOperators

/-- Stabilizer witnesses suffice to trivialize an orbitwise crossed cocycle. -/
theorem orbit_coboundary_of_stabilizers {G Q A : Type*} [Group G] [MulAction G Q]
    [AddCommGroup A] [DistribMulAction G A] (t : G → Q → A)
    (cross : ∀ g h q, t (g*h) q = t g (h • q) + g • t h q)
    (localWitness : ∀ q, ∃ P : A, ∀ g, g • q = q → t g q = g • P - P) :
    ∃ B : Q → A, ∀ g q, t g q = g • B q - B (g • q) := by
  classical
  let base (q : Q) := (Quotient.mk (MulAction.orbitRel G Q) q).out
  have reach (q : Q) : ∃ h : G, h • base q = q := by
    have same := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G Q) q))
    obtain ⟨h,hh⟩ := same
    exact ⟨h⁻¹, by rw [show base q = h • q from hh.symm,inv_smul_smul]⟩
  let s (q : Q) := (reach q).choose
  have hs (q : Q) : s q • base q = q := (reach q).choose_spec
  let P (q : Q) := (localWitness q).choose
  refine ⟨fun q => s q • P (base q) - t (s q) (base q),fun g q => ?_⟩
  have same : base (g • q) = base q := congrArg Quotient.out
    (Quotient.sound (show MulAction.orbitRel G Q (g • q) q from ⟨g,rfl⟩))
  let u := s (g • q)
  let h := u⁻¹ * (g*s q)
  have hu : u • base q = g • q := same ▸ hs (g • q)
  have fix : h • base q = base q := by simp only [h,mul_smul,hs,←hu,inv_smul_smul]
  have e := cross u h (base q)
  rw [fix,(localWitness (base q)).choose_spec h fix,show u*h = g*s q by simp [h],
    cross, hs] at e
  change t g q = g • (s q • P (base q) - t (s q) (base q)) -
    (u • P (base (g • q)) - t u (base (g • q)))
  rw [same,smul_sub]
  change _ = t u (base q) + u • (h • P (base q) - P (base q)) at e
  rw [smul_sub,←mul_smul,show u*h = g*s q by simp [h],mul_smul] at e
  abel_nf at *
  grind

/-- Summing the assembled witnesses gives a single principal class on the local group. -/
theorem orbit_sum_principal {G Q A : Type*} [Group G] [MulAction G Q] [Fintype Q]
    [AddCommGroup A] [DistribMulAction G A] (t : G → Q → A)
    (cross : ∀ g h q, t (g*h) q = t g (h • q) + g • t h q)
    (localWitness : ∀ q, ∃ P : A, ∀ g, g • q = q → t g q = g • P - P) :
    ∃ B : A, ∀ g, ∑ q, t g q = g • B - B := by
  obtain ⟨b,hb⟩ := orbit_coboundary_of_stabilizers t cross localWitness
  refine ⟨∑ q, b q,fun g => ?_⟩
  simp only [hb,Finset.sum_sub_distrib,←Finset.smul_sum]
  exact congrArg (g • (∑ q, b q) - ·) (Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm Q) b)

end DyadicDescent
#print axioms DyadicDescent.orbit_coboundary_of_stabilizers
#print axioms DyadicDescent.orbit_sum_principal

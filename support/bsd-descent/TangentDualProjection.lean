import GeneralIsogenySha

namespace DyadicDescent
open WeierstrassCurve.Affine IsogenyFiber
open scoped Classical
variable {K : Type} [Field K] [CharZero K]

theorem descent_geometric_kernel {a b : K} (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (Q : ((descentModel a b).baseChange (AlgebraicClosure K)).Point)
    (hT : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0) :
    descentGeometricHom a b hb hd Q=0 ↔ Q=0 ∨ Q=.some 0 0 hT := by
  unfold descentGeometricHom
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,map_eq_zero_iff _ (castPoints _).injective]
  let A := algebraMap K (AlgebraicClosure K)
  have disc : (A a)^2-4*A b ≠ 0 := by simpa [A,map_ofNat] using (map_ne_zero A).mpr hd
  have eqn : (descentModel a b).baseChange (AlgebraicClosure K) = descentModel (A a) (A b) := by
    ext <;> simp [A,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  change descentIsogeny _ _ ((map_ne_zero A).mpr hb) disc (castPoints eqn Q) = 0 ↔ _
  rw [descentIsogeny_kernel]
  rw [map_eq_zero_iff _ (castPoints _).injective]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ((castPoints eqn).injective (h.trans (cast_some eqn 0 0 hT).symm))
  · rintro (h|rfl)
    · exact Or.inl h
    · exact Or.inr (cast_some eqn 0 0 hT)

/-- Every nonkernel geometric two-torsion point maps under the normalized dual
to the distinguished point of the original curve. -/
theorem tangent_dual_projection {a b : K} (hb : b ≠ 0) (hd : a^2-4*b ≠ 0)
    (U : ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Point)
    (hT : ((descentModel (-2*a) (a^2-4*b)).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (hQ : ((descentModel a b).baseChange (AlgebraicClosure K)).Nonsingular 0 0)
    (nu : U ≠ 0) (nT : U ≠ .some 0 0 hT) (two : U+U=0) :
    descentDual a b hb hd U=.some 0 0 hQ := by
  have n : descentDual a b hb hd U ≠ 0 := fun h =>
    ((descentDual_kernel a b hb hd U hT).mp h).elim nu nT
  apply ((descent_geometric_kernel hb hd _ hQ).mp ?_).resolve_left n
  obtain ⟨P,rfl⟩ := descentGeometric_surjective a b hb hd U
  rw [descentDual_comp,map_add]
  exact two
end DyadicDescent
#print axioms DyadicDescent.tangent_dual_projection

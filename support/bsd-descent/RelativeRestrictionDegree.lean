import AbsoluteOddRestriction

namespace DyadicDescent
open ContinuousCohomology WeierstrassCurve CategoryTheory
open scoped Classical

theorem relative_degree_kills_restriction {K L : Type} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] (E : Affine K)
    (z : cocycles E.galoisRepresentation 1)
    (kill : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 1).hom (π _ 1 z) = 0) : Module.finrank K L • π _ 1 z = 0 := by
  classical
  let G := Field.absoluteGaloisGroup K
  let φ := Field.absoluteGaloisGroup.map (algebraMap K L)
  let H := φ.toMonoidHom.range
  have idx : H.index = Module.finrank K L := absolute_restriction_index
  letI : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (show H.index ≠ 0 by
    rw [idx]; exact Module.finrank_pos.ne')
  let := Fintype.ofFinite (G ⧸ H)
  obtain ⟨Q,hQ⟩ := DescentPrincipal.inhom_of_map_eq_zero φ z kill
  have principal (g : G) (h : g ∈ H) :
      DescentPrincipal.inhom _ z g = E.galoisRepresentation.ρ g Q - Q := by
    obtain ⟨σ,rfl⟩ := h
    exact hQ σ
  rw [←idx]
  obtain ⟨w,hw,eval⟩ := IsogenyFiber.subtract_principal E z Q
  let d := DescentPrincipal.inhom E.galoisRepresentation w
  have zero (g : G) (h : g ∈ H) : d g = 0 := by
    change DescentPrincipal.inhom _ w g = 0
    rw [eval,principal g h,sub_self]
  let u (q : G ⧸ H) := d q.out
  have key (g : G) : u (QuotientGroup.mk g) = d g := by
    obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul H g
    change d _ = d g
    rw [hk]
    exact (DescentPrincipal.inhom_mul w g k.val).trans (by rw [show DescentPrincipal.inhom _ w k.val = 0 from zero _ k.property,map_zero,add_zero])
  have act (g : G) (q : G ⧸ H) : u (g • q) = d g + E.galoisRepresentation.ρ g (u q) := by
    induction q using QuotientGroup.induction_on with
    | _ h =>
      change u (QuotientGroup.mk (g*h)) = d g + E.galoisRepresentation.ρ g (u (QuotientGroup.mk h))
      rw [key,key]; exact DescentPrincipal.inhom_mul w g h
  have sum (g : G) := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) u
  rw [←hw,←map_nsmul]
  apply DescentPrincipal.π_eq_zero_of_inhom _ (-(∑ q, u q))
  intro g
  have mult : DescentPrincipal.inhom _ (H.index • w) g = H.index • d g := by
    unfold d DescentPrincipal.inhom
    rw [map_nsmul]; rfl
  rw [mult,map_neg]
  change H.index • d g = _
  have eq := sum g
  change ∑ q, u (g • q) = ∑ q, u q at eq
  simp only [act,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at eq
  rw [show H.index = Fintype.card (G ⧸ H) from Nat.card_eq_fintype_card]
  rw [sub_neg_eq_add,add_comm,← sub_eq_add_neg]
  exact eq_sub_of_add_eq eq

end DyadicDescent
#print axioms DyadicDescent.relative_degree_kills_restriction

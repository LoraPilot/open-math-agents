import DyadicKummerQuotient
import CyclicCubicFiniteCertificate

/-! The dyadic Kummer count in terms of points on the original equation. -/
namespace DyadicDescent
open WeierstrassCurve Affine
variable {K : Type} [Field K] [NumberField K] [DecidableEq K]

theorem fixed_points_equiv (E : Affine K) : Nonempty (E.Point ≃+ galoisFixedPoints E) := by
  classical
  let L := AlgebraicClosure K
  let : IsGalois K L := IsGalois.mk
  let f := Point.baseChange (W' := E) K L
  let F := f.codRestrict (galoisFixedPoints E) (fun P g => Point.map_baseChange g.toAlgHom P)
  have onto : Function.Surjective F := by
    rintro ⟨P,hP⟩
    change ∀ g, E.galoisRepresentation.ρ g P = P at hP
    cases P with
    | zero => exact ⟨0,Subtype.ext f.map_zero⟩
    | some x y h =>
      have coords (g : Field.absoluteGaloisGroup K) : g.toAlgHom x = x ∧ g.toAlgHom y = y :=
        Point.some.inj (hP g)
      obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) x).mpr
        (fun g => (coords g).1)
      obtain ⟨b,hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) y).mpr
        (fun g => (coords g).2)
      subst x
      subst y
      have hs := (E.baseChange_nonsingular (Algebra.ofId K L).injective a b).mp h
      exact ⟨.some a b hs,Subtype.ext rfl⟩
  have eq : E.baseChange K = E := E.map_id
  have dom : Nonempty ((E.baseChange K).Point ≃+ galoisFixedPoints E) :=
    ⟨AddEquiv.ofBijective F ⟨fun _ _ h => Point.map_injective _ (congrArg Subtype.val h),onto⟩⟩
  rwa [eq] at dom

theorem mordell_weil_selmer_count (E : Affine K) [E.IsElliptic] (n : ℕ) :
    let m := 2^n
    Nat.card (SelmerAt E m) = Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) m).range) *
      Nat.card ((nsmulAddMonoidHom (α := E.tateShafarevich) m).ker) := by
  intro m
  obtain ⟨e⟩ := fixed_points_equiv E
  let H := (nsmulAddMonoidHom (α := E.Point) m).range
  let J := (nsmulAddMonoidHom (α := galoisFixedPoints E) m).range
  have mapped : H.map e.toAddMonoidHom = J := by
    ext x
    constructor
    · rintro ⟨_,⟨P,rfl⟩,rfl⟩
      exact ⟨e P,(map_nsmul e m P).symm⟩
    · rintro ⟨Q,rfl⟩
      exact ⟨m • e.symm Q,⟨_,rfl⟩,by simp⟩
  have size := Nat.card_congr (QuotientAddGroup.congr H J e mapped).toEquiv
  exact (dyadic_selmer_card E n).trans (congrArg (· * _) size.symm)

theorem cyclic_cubic_finite_iff_selmer_count (E : Affine ℚ) [E.IsElliptic]
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L] [DecidableEq L]
    [L.fixingSubgroup.Normal] [FiniteDimensional ℚ L] (degree : Module.finrank ℚ L = 3)
    (base : {x : E.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite) :
    let D := E.baseChange L
    {x : D.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite ↔
      ∃ n : ℕ, let m := 2^(n+1)
        Nat.card (SelmerAt D m) < Nat.card (D.Point ⧸ (nsmulAddMonoidHom (α := D.Point) m).range) * m^2 := by
  intro D
  let : D.IsElliptic := by
    change (E.map (algebraMap ℚ L)).IsElliptic
    infer_instance
  refine (cyclic_cubic_finite_iff_small_layer E L degree base).trans ?_
  apply exists_congr
  intro n
  let m := 2^(n+1)
  let : Finite ((nsmulAddMonoidHom (α := selmerCocycles D) m).ker) :=
    Set.finite_coe_iff.mpr (finite_selmer_level D (n+1))
  let : Finite (SelmerAt D m) := Quotient.finite _
  let b := Nat.card (D.Point ⧸ (nsmulAddMonoidHom (α := D.Point) m).range)
  let a := Nat.card ((nsmulAddMonoidHom (α := D.tateShafarevich) m).ker)
  have size : Nat.card (SelmerAt D m) = b*a := mordell_weil_selmer_count D (n+1)
  have pos : 0 < b := by
    have nonzero : Nat.card (SelmerAt D m) ≠ 0 := Nat.card_pos.ne'
    exact Nat.pos_of_ne_zero (fun h => nonzero (by simpa [h] using size))
  change a < m^2 ↔ Nat.card (SelmerAt D m) < b*m^2
  rw [size,Nat.mul_lt_mul_left pos]

end DyadicDescent
#print axioms DyadicDescent.mordell_weil_selmer_count
#print axioms DyadicDescent.cyclic_cubic_finite_iff_selmer_count

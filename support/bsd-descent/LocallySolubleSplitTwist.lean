import LocalSplitRootLabels

/-! A single twist of the split intersection from the tower, soluble at every place. -/
namespace DyadicDescent
open WeierstrassCurve Affine IsogenyFiber CategoryTheory ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical

def SolubleSplitTwist {K : Type} [Field K] (V : Type) [Field V] [Algebra K V] (a B r d : K) : Prop :=
  let f := algebraMap K V
  ∃ u v x y : V, (u ≠ 0 ∨ v ≠ 0) ∧ f r*u^2-(f a+2*f B)*v^2=f d*x^2 ∧
    f r*u^2-(f a-2*f B)*v^2=f r*f d*y^2

theorem split_twist_of_restriction {K V : Type} [Field K] [CharZero K] [Field V] [CharZero V]
    [Algebra K V] (a B r d : K) (nb : B ≠ 0) (hd : a^2-4*B^2 ≠ 0) (nr : r ≠ 0) (nd : d ≠ 0)
    (t q : AlgebraicClosure K) (tr : t^2=algebraMap K _ r) (qd : q^2=algebraMap K _ d) :
    let E := descentModel (-2*a) (a^2-4*B^2)
    let A := algebraMap K (AlgebraicClosure K)
    ∀ (hU : (E.baseChange _).Nonsingular (A a+2*A B) 0) (hT : (E.baseChange (AlgebraicClosure K)).Nonsingular 0 0)
      (z : cocycles E.galoisRepresentation 1),
      (∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
        (if g.toAlgHom t=t then 0 else Point.some _ _ hU)+(if g.toAlgHom q=q then 0 else Point.some _ _ hT)) →
      (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K V)) (𝟙 _) 1).hom (π _ 1 z)=0 →
      SolubleSplitTwist V a B r d := by
  intro E A hU hT z hz res
  let f := algebraMap K V
  let L := AlgebraicClosure V
  let l := algebraMap V L
  obtain ⟨j,eq,P,act⟩ := iterated_character_witness E t q _ _ z hz res
  have scalar (s : K) : j (A s)=l (f s) := (j.commutes s).trans (IsScalarTower.algebraMap_apply K V L s)
  have model : E.baseChange V=descentModel (-2*f a) ((f a)^2-4*(f B)^2) := by
    ext <;> simp [E,f,descentModel,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_ofNat]
  obtain ⟨bc,ij,ik,jk,hi,hj,hk,sum,two⟩ := base_changed_split_root_labels (L := L)
    (f a) (f B) ((map_ne_zero f).mpr nb) (by simpa [map_ofNat] using (map_ne_zero f).mpr hd) _ model
  let : IsGalois V L := IsGalois.mk
  apply projective_split_witness_descent (f a) (f B) (f r) (f d) (j t) (j q) (E.baseChange V)
    ((map_ne_zero f).mpr nr) ((map_ne_zero f).mpr nd) (by rw [←map_pow,tr]; exact scalar r)
    (by rw [←map_pow,qd]; exact scalar d) bc ij ik jk hi hj hk sum two P
  have T : castPoints eq (Point.map (W' := E) j (.some _ _ hT))=Point.some _ _ hi := by
    rw [Point.map_some,cast_some,Point.some.injEq]; exact ⟨map_zero _,map_zero _⟩
  have U : castPoints eq (Point.map (W' := E) j (.some _ _ hU))=Point.some _ _ hj := by
    rw [Point.map_some,cast_some,Point.some.injEq]
    exact ⟨by simp only [map_add,map_mul,map_ofNat,scalar]; rfl,map_zero _⟩
  intro g
  simpa only [T,U] using act g

theorem tower_has_locally_soluble_split_twist {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : 2 • S 1=S 0) :
    ∃ (r d : K) (t q : AlgebraicClosure K), r ≠ 0 ∧ d ≠ 0 ∧ t^2=algebraMap K _ r ∧
      q^2=algebraMap K _ d ∧
      (∀ p : InfinitePlace K, SolubleSplitTwist p.Completion a B r d) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) ∧
      (∃ hU hT z, π _ 1 z=(descentShaHom a (B^2) hb hd (S 1)).val ∧
        ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          (if g.toAlgHom t=t then 0 else Point.some (algebraMap K _ a+2*algebraMap K _ B) 0 hU)+
          (if g.toAlgHom q=q then 0 else Point.some 0 0 hT)) ∧
      ∃ hP p, π _ 1 p=(S 0).val ∧ ∀ g : Field.absoluteGaloisGroup K,
        DescentPrincipal.inhom _ p g=if g.toAlgHom t=t then 0 else Point.some 0 0 hP := by
  obtain ⟨r,d,t,q,hU,hT,z,nr,nd,tr,qd,rep,hz,source⟩ := split_tower_character_pair a B hb hd S kill half
  have sha := (rep.symm ▸ (descentShaHom a (B^2) hb hd (S 1)).property)
  have nb : B ≠ 0 := fun h => hb (by simp [h])
  refine ⟨r,d,t,q,nr,nd,tr,qd,fun p => ?_,fun p => ?_,⟨hU,hT,z,rep,hz⟩,source⟩
  · let : CharZero p.Completion := Algebra.charZero_of_charZero K _
    exact split_twist_of_restriction a B r d nb hd nr nd t q tr qd hU hT z hz
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp sha.1 p)
  · let : CharZero (p.adicCompletion K) := Algebra.charZero_of_charZero K _
    exact split_twist_of_restriction a B r d nb hd nr nd t q tr qd hU hT z hz
      ((ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp sha.2 p)

end DyadicDescent
#print axioms DyadicDescent.tower_has_locally_soluble_split_twist

import SplitTranslationSigns

/-! Descend an affine Galois witness for the pair of characters to split quadrics. -/
namespace DyadicDescent
open WeierstrassCurve Affine
open scoped Classical

theorem affine_split_witness_descent {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [IsGalois K L] (a B r d : K) (t q x y : L)
    (nt : t ≠ 0) (nq : q ≠ 0) (tr : t^2=algebraMap K L r) (qd : q^2=algebraMap K L d) :
    let j := algebraMap K L (a+2*B)
    let k := algebraMap K L (a-2*B)
    ∀ (W : Affine L) (_ : W.a₁=0) (_ : W.a₂= -(0+j+k)) (_ : W.a₃=0)
      (_ : x ≠ 0) (_ : x ≠ j) (_ : x ≠ k) (_ : y ≠ 0)
      (_ : 0 ≠ j) (_ : 0 ≠ k) (_ : j ≠ k) (_ : y^2=x*(x-j)*(x-k))
      (hi : W.Nonsingular 0 0) (hj : W.Nonsingular j 0) (hk : W.Nonsingular k 0)
      (hp : W.Nonsingular x y)
      (_ : Point.some j 0 hj+Point.some 0 0 hi=Point.some k 0 hk),
      (∀ g : L ≃ₐ[K] L, ∃ hg : W.Nonsingular (g x) (g y),
        Point.some _ _ hg - Point.some _ _ hp =
          (if g t=t then 0 else Point.some _ _ hj)+(if g q=q then 0 else Point.some _ _ hi)) →
      ∃ u v w : K, r*u^2-(a+2*B)=d*v^2 ∧ r*u^2-(a-2*B)=r*d*w^2 := by
  intro j k W h1 h2 h3 xi xj xk ny ij ik jk curve hi hj hk hp sum act
  let F := duplicationRadical 0 j k x y
  let G := duplicationRadical j k 0 x y
  let H := duplicationRadical k 0 j x y
  have sq0 := duplication_radical_square 0 j k x y ny (by simpa using curve)
  have sq1 := duplication_radical_square j k 0 x y ny (by rw [curve]; ring)
  have sq2 := duplication_radical_square k 0 j x y ny (by rw [curve]; ring)
  refine split_quadrics_of_radical_characters a B r d t q F G H (F^2) nt nq tr qd rfl ?_ ?_ ?_
  · change (duplicationRadical j k 0 x y)^2=(duplicationRadical 0 j k x y)^2-j
    rw [sq0,sq1]; ring
  · change (duplicationRadical k 0 j x y)^2=(duplicationRadical 0 j k x y)^2-k
    rw [sq0,sq2]; ring
  intro g
  obtain ⟨hg,actg⟩ := act g
  have signs := split_translation_sign_table W 0 j k x y (g x) (g y) h1 h2 h3 xi xj xk ny
    ij ik jk (by simpa using curve) hi hj hk hp hg sum (decide (g t ≠ t)) (decide (g q ≠ q))
    (by simpa using actg)
  have gj : g j=j := g.commutes _
  have gk : g k=k := g.commutes _
  have equiv (i m n : L) (fi : g i=i) (fm : g m=m) (fnn : g n=n) :
      g (duplicationRadical i m n x y)=duplicationRadical i m n (g x) (g y) := by
    simp [duplicationRadical,fi,fm,fnn,map_ofNat]
  rw [show g F=_ from equiv 0 j k (map_zero g) gj gk,
      show g G=_ from equiv j k 0 gj gk (map_zero g),
      show g H=_ from equiv k 0 j gk (map_zero g) gj, signs.1,signs.2.1,signs.2.2,map_mul]
  have sign (s : L) (v : K) (hs : s^2=algebraMap K L v) : g s=s ∨ g s= -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [←map_pow,hs,g.commutes]
  rcases sign t r tr with ht|ht <;> rcases sign q d qd with hq|hq <;>
    simp [ht,hq,neg_ne_self.mpr nt,neg_ne_self.mpr nq,F,G,H]

end DyadicDescent
#print axioms DyadicDescent.affine_split_witness_descent

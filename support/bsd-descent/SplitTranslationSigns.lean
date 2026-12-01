import SplitDuplicationRadicals

/-! The four two-torsion translations act on the three duplication radicals. -/
namespace DyadicDescent
open WeierstrassCurve Affine

private theorem radical_swap {F : Type*} [Field F] (i j k x y : F) :
    duplicationRadical i j k x y=duplicationRadical i k j x y := by
  unfold duplicationRadical
  rw [mul_comm (i-j)]

private theorem root_signs {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (W : Affine F) (i j k x y X Y : F) (h1 : W.a₁=0) (h2 : W.a₂= -(i+j+k))
    (h3 : W.a₃=0) (nx : x ≠ i) (ny : y ≠ 0) (ij : i ≠ j) (ik : i ≠ k)
    (curve : y^2=(x-i)*(x-j)*(x-k)) (hi : W.Nonsingular i 0)
    (hp : W.Nonsingular x y) (hq : W.Nonsingular X Y)
    (add : Point.some i 0 hi+Point.some x y hp=Point.some X Y hq) :
    duplicationRadical i j k X Y=duplicationRadical i j k x y ∧
    duplicationRadical j k i X Y= -duplicationRadical j k i x y ∧
    duplicationRadical k i j X Y= -duplicationRadical k i j x y := by
  obtain ⟨rfl,rfl⟩ := split_root_translation_coordinates W i j k x y X Y h1 h2 h3 nx curve hi hp hq add
  have s := duplication_radical_translate i j k x y ij ik nx ny
  have v := (duplication_radical_translate i k j x y ik ij nx ny).2
  rw [mul_comm (i-k) (i-j)] at v
  exact ⟨s.1,(radical_swap j k i ..).trans (s.2.trans (congrArg Neg.neg (radical_swap j i k ..))),v⟩

/-- The nonkernel character negates the first radical, the kernel character
negates the second, and their product controls the third. -/
theorem split_translation_sign_table {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (W : Affine F) (i j k x y X Y : F) (h1 : W.a₁=0) (h2 : W.a₂= -(i+j+k))
    (h3 : W.a₃=0) (xi : x ≠ i) (xj : x ≠ j) (xk : x ≠ k) (ny : y ≠ 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (curve : y^2=(x-i)*(x-j)*(x-k))
    (hi : W.Nonsingular i 0) (hj : W.Nonsingular j 0) (hk : W.Nonsingular k 0)
    (hp : W.Nonsingular x y) (hq : W.Nonsingular X Y)
    (sum : Point.some j 0 hj+Point.some i 0 hi=Point.some k 0 hk) (b c : Bool)
    (act : Point.some X Y hq-Point.some x y hp =
      (if b then Point.some j 0 hj else 0)+(if c then Point.some i 0 hi else 0)) :
    duplicationRadical i j k X Y=(if b then -1 else 1)*duplicationRadical i j k x y ∧
    duplicationRadical j k i X Y=(if c then -1 else 1)*duplicationRadical j k i x y ∧
    duplicationRadical k i j X Y=(if b != c then -1 else 1)*duplicationRadical k i j x y := by
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,add_zero,
    one_mul,neg_one_mul] at act ⊢
  · obtain ⟨rfl,rfl⟩ := (Point.some.injEq ..).mp (sub_eq_zero.mp act)
    simp
  · simpa using root_signs W i j k x y X Y h1 h2 h3 xi ny ij ik curve hi hp hq (sub_eq_iff_eq_add.mp act).symm
  · obtain ⟨a,d,e⟩ := root_signs W j k i x y X Y h1 (by rw [h2]; ring) h3 xj ny jk ij.symm
      (by rw [curve]; ring) hj hp hq (sub_eq_iff_eq_add.mp act).symm
    simpa using And.intro e (And.intro a d)
  · rw [sum] at act
    obtain ⟨a,d,e⟩ := root_signs W k i j x y X Y h1 (by rw [h2]; ring) h3 xk ny ik.symm jk.symm
      (by rw [curve]; ring) hk hp hq (sub_eq_iff_eq_add.mp act).symm
    simpa using And.intro d (And.intro e a)

end DyadicDescent
#print axioms DyadicDescent.split_translation_sign_table

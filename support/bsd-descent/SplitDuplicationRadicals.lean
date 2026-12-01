import SplitCharacterRestriction

/-! Explicit square roots at the doubled point and their translation signs. -/
namespace DyadicDescent

/-- At the root i of a split cubic with other roots j,k, this function is
a square root of the doubled abscissa minus i. -/
def duplicationRadical {F : Type*} [Field F] (i j k x y : F) : F :=
  ((x-i)^2-(i-j)*(i-k))/(2*y)

theorem duplication_radical_square {F : Type*} [Field F] [CharZero F]
    (i j k x y : F) (ny : y ≠ 0) (curve : y^2=(x-i)*(x-j)*(x-k)) :
    (duplicationRadical i j k x y)^2 =
      ((3*x^2-2*(i+j+k)*x+(i*j+i*k+j*k))/(2*y))^2 + (i+j+k)-2*x-i := by
  unfold duplicationRadical
  field_simp [ny]
  linear_combination 4*(2*x-j-k)*curve

/-- Translation by the two-torsion point at i fixes its radical and
negates the radical at j. Interchanging j and k covers the third root. -/
theorem duplication_radical_translate {F : Type*} [Field F] [CharZero F]
    (i j k x y : F) (hij : i ≠ j) (hik : i ≠ k) (nx : x ≠ i) (ny : y ≠ 0) :
    let m := (i-j)*(i-k)
    let X := i+m/(x-i)
    let Y := -m*y/(x-i)^2
    duplicationRadical i j k X Y=duplicationRadical i j k x y ∧
      duplicationRadical j i k X Y= -duplicationRadical j i k x y := by
  dsimp [duplicationRadical]
  constructor <;> field_simp [sub_ne_zero.mpr hij,sub_ne_zero.mpr hik,sub_ne_zero.mpr nx,ny] <;> ring

/-- Matching the three radical characters with t,q,tq descends the actual
affine coordinates of the fixed-twist quadrics. -/
theorem split_quadrics_of_radical_characters {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] (a B r d : K) (t q A C D X : L)
    (nt : t ≠ 0) (nq : q ≠ 0) (tr : t^2=algebraMap K L r) (qd : q^2=algebraMap K L d)
    (hA : A^2=X) (hC : C^2=X-algebraMap K L (a+2*B))
    (hD : D^2=X-algebraMap K L (a-2*B))
    (chars : ∀ g : L ≃ₐ[K] L, g A*t=A*g t ∧ g C*q=C*g q ∧ g D*(t*q)=D*g (t*q)) :
    ∃ u x y : K, r*u^2-(a+2*B)=d*x^2 ∧ r*u^2-(a-2*B)=r*d*y^2 := by
  have descend (z v : L) (nv : v ≠ 0) (h : ∀ g : L ≃ₐ[K] L, g z*v=z*g v) :
      ∃ k : K, algebraMap K L k*v=z := by
    obtain ⟨k,hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (z/v)).mpr
      (fun g => by rw [map_div₀]; exact (div_eq_div_iff (fun e => nv (g.injective (e.trans (map_zero g).symm))) nv).mpr (h g))
    exact ⟨k,(eq_div_iff nv).mp hk⟩
  obtain ⟨u,hu⟩ := descend A t nt (fun g => (chars g).1)
  obtain ⟨x,hx⟩ := descend C q nq (fun g => (chars g).2.1)
  obtain ⟨y,hy⟩ := descend D (t*q) (mul_ne_zero nt nq) (fun g => (chars g).2.2)
  rw [←hu,mul_pow,tr] at hA
  rw [←hx,mul_pow,qd] at hC
  rw [←hy,mul_pow,mul_pow,tr,qd] at hD
  refine ⟨u,x,y,?_,?_⟩ <;> apply (algebraMap K L).injective <;>
    simp only [map_sub,map_mul,map_pow]
  · linear_combination hA-hC
  · rw [map_sub,map_mul] at hD
    linear_combination hA-hD

/-- Every moved geometric witness on a split model belongs to the common
domain of all three translation formulas. -/
theorem moved_split_witness_coordinates {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero L] [DecidableEq L] (E : WeierstrassCurve.Affine K) (e f : K)
    (model : E.baseChange L = descentModel (-(algebraMap K L e+algebraMap K L f))
      (algebraMap K L e*algebraMap K L f))
    (P : (E.baseChange L).Point) (g : L ≃ₐ[K] L)
    (moved : WeierstrassCurve.Affine.Point.map (W' := E) g.toAlgHom P ≠ P) :
    ∃ (x y : L) (h : (E.baseChange L).Nonsingular x y), P = .some x y h ∧
      y ≠ 0 ∧ x ≠ 0 ∧ x ≠ algebraMap K L e ∧ x ≠ algebraMap K L f ∧
      y^2=x*(x-algebraMap K L e)*(x-algebraMap K L f) := by
  cases P with
  | zero => exact False.elim (moved (map_zero _))
  | some x y h =>
    have onCurve := h.1
    rw [model,model_eq] at onCurve
    have eq : y^2=x*(x-algebraMap K L e)*(x-algebraMap K L f) := by
      linear_combination onCurve
    have ny : y ≠ 0 := by
      rintro rfl
      apply moved
      rw [WeierstrassCurve.Affine.Point.map_some]
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      refine ⟨?_,map_zero _⟩
      have roots : x=0 ∨ x=algebraMap K L e ∨ x=algebraMap K L f := by
        simpa [mul_eq_zero,sub_eq_zero,or_assoc] using eq.symm
      rcases roots with h0|he|hf
      · rw [h0,map_zero]
      · rw [he]; exact g.commutes _
      · rw [hf]; exact g.commutes _
    have prod := eq.symm.trans_ne (pow_ne_zero 2 ny)
    exact ⟨x,y,h,rfl,ny,left_ne_zero_of_mul (left_ne_zero_of_mul prod),
      sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul prod)),
      sub_ne_zero.mp (right_ne_zero_of_mul prod),eq⟩

open WeierstrassCurve Affine in
/-- The rational substitutions in the sign calculation are the coordinates
of addition by the registered geometric point (i,0). -/
theorem split_root_translation_coordinates {F : Type*} [Field F] [DecidableEq F]
    (W : Affine F) (i j k x y X Y : F) (h1 : W.a₁=0) (h2 : W.a₂= -(i+j+k))
    (h3 : W.a₃=0) (nx : x ≠ i) (curve : y^2=(x-i)*(x-j)*(x-k))
    (hT : W.Nonsingular i 0) (hP : W.Nonsingular x y) (hQ : W.Nonsingular X Y)
    (add : Point.some i 0 hT+Point.some x y hP=Point.some X Y hQ) :
    X=i+(i-j)*(i-k)/(x-i) ∧ Y= -((i-j)*(i-k))*y/(x-i)^2 := by
  have slope : W.slope i x 0 y=y/(x-i) := by
    rw [slope_of_X_ne nx.symm]
    field_simp [sub_ne_zero.mpr nx,sub_ne_zero.mpr nx.symm]; ring
  have ax : W.addX i x (y/(x-i))=i+(i-j)*(i-k)/(x-i) := by
    unfold addX
    rw [h1,h2]
    field_simp [sub_ne_zero.mpr nx]
    linear_combination curve
  rw [Point.add_of_X_ne nx.symm,Point.some.injEq] at add
  obtain ⟨ex,ey⟩ := add
  constructor
  · exact ex.symm.trans (slope ▸ ax)
  · rw [←ey,slope,addY,negY,negAddY,ax,h1,h3]
    field_simp [sub_ne_zero.mpr nx]; ring

end DyadicDescent
#print axioms DyadicDescent.duplication_radical_square
#print axioms DyadicDescent.duplication_radical_translate
#print axioms DyadicDescent.split_quadrics_of_radical_characters
#print axioms DyadicDescent.moved_split_witness_coordinates
#print axioms DyadicDescent.split_root_translation_coordinates

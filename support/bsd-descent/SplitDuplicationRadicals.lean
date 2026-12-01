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

end DyadicDescent
#print axioms DyadicDescent.duplication_radical_square
#print axioms DyadicDescent.duplication_radical_translate
#print axioms DyadicDescent.split_quadrics_of_radical_characters

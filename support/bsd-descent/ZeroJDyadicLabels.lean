import DyadicNormConic
import ZeroJDescentPair

/-! Dyadic label restrictions on both isogeny quartics of a pointed zero-j curve. -/
namespace DyadicDescent

theorem zero_j_dyadic_labels {F : Type} {Γ R : Type*} [Field F] [CharZero F]
    [LinearOrderedCommGroupWithZero Γ] [CommRing R] [Algebra R F]
    (ν : Valuation F Γ) (ints : ν.Integers R) (q : R →+* ZMod 8)
    (a b : F) [(descentModel a b).IsElliptic] (hj : (descentModel a b).j = 0)
    (hb : b ≠ 0) (D : R) (nd : D ≠ 0) (t : F) (nt : t ≠ 0) :
    let r := algebraMap R F D*t^2
    (LocallySolubleQuartic F a b r → q D ∈ ({0,1,4,5,6} : Finset (ZMod 8))) ∧
    (LocallySolubleQuartic F (-2*a) (a^2-4*b) r →
      q D ∈ ({0,1,3,4,5,7} : Finset (ZMod 8))) := by
  obtain ⟨c,_,bval,dval,_⟩ := zero_j_descent_pair a b hj
  have nc : c ≠ 0 := by intro h; exact hb (by simp [bval,h])
  intro r
  have test (B : R) (middle : F)
      (sol : LocallySolubleQuartic F middle (algebraMap R F B*c^2) r) :
      ∃ x y z : ZMod 8, (y=1 ∨ z=1) ∧ x^2=q D*y^2+q B*z^2 := by
    obtain ⟨X,Y,Z,h,eq⟩ := quartic_primitive_norm_conic ν ints B D nd middle c t nc nt sol
    refine ⟨q X,q Y,q Z,h.imp (fun e => by rw [e,map_one]) (fun e => by rw [e,map_one]),?_⟩
    simpa only [map_add,map_mul,map_pow] using congrArg q eq
  constructor
  · intro sol
    obtain ⟨x,y,z,h,eq⟩ := test 3 a (by simpa only [map_ofNat,←bval] using sol)
    rw [map_ofNat] at eq
    exact (by decide : ∀ d x y z : ZMod 8, (y=1 ∨ z=1) →
      x^2=d*y^2+3*z^2 → d ∈ ({0,1,4,5,6} : Finset (ZMod 8))) _ _ _ _ h eq
  · intro sol
    obtain ⟨x,y,z,h,eq⟩ := test (-3) (-2*a) (by simpa only [map_neg,map_ofNat,←dval] using sol)
    rw [map_neg,map_ofNat] at eq
    exact (by decide : ∀ d x y z : ZMod 8, (y=1 ∨ z=1) →
      x^2=d*y^2+(-3)*z^2 → d ∈ ({0,1,3,4,5,7} : Finset (ZMod 8))) _ _ _ _ h eq

end DyadicDescent
#print axioms DyadicDescent.zero_j_dyadic_labels

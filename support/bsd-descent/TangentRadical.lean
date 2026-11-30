import QuarticTangents
namespace DyadicDescent

/-- A fixed-root action multiplies by its sign. An action interchanging the
two descent roots also exchanges a radical with its complementary radical. -/
def actOnTangentRadical {F : Type*} [Field F] (m B sign : F) (swap : Bool) (v : F) : F :=
  if swap then sign*(B*m/v) else sign*v

/-- The extra sign is exactly the action on sqrt(b) when the second automorphism
interchanges the descent roots. This is the twisted cocycle identity. -/
theorem tangent_radical_composition {F : Type*} [Field F] (g : F ≃+* F)
    (m B e f v : F) (i j : Bool) (nm : m ≠ 0) (nB : B ≠ 0) (nv : v ≠ 0)
    (he : e^2=1) (gm : g m=m) (gf : g f=f) (gv : g v=actOnTangentRadical m B e i v) :
    g (actOnTangentRadical m B f j v) =
    actOnTangentRadical m B (e*f*(if j then g B/B else 1)) (xor i j) v := by
  have ne : e ≠ 0 := by rintro rfl; simp at he
  cases i <;> cases j <;> simp [actOnTangentRadical,map_div₀,gm,gf,gv] <;> field_simp <;>
    ring_nf <;> simp [he]
end DyadicDescent
#print axioms DyadicDescent.tangent_radical_composition

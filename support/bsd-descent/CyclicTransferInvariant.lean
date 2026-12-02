import NormalTransferTrace

namespace DyadicDescent

/-- For a cyclic quotient, a coboundary correction for one generator supplies
the corrections for every representative used in the transfer. -/
theorem cyclic_transfer_invariant {G A : Type*} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (H : Subgroup G) [hn : H.Normal] (c : H → A)
    (cross : ∀ a b, c (a*b) = c a + a.val • c b)
    (t : G) (gen : ∀ q : G ⧸ H, ∃ n : ℕ, (QuotientGroup.mk t)^n = q)
    (one : ∃ P : A, ∀ h : H, t • c ⟨t⁻¹*h.val*t,hn.conj_mem' _ h.prop _⟩ - c h =
      h.val • P - P) :
    ∀ q : G ⧸ H, ∃ P : A, ∀ h : H, q.out •
      c ⟨q.out⁻¹*h.val*q.out,hn.conj_mem' _ h.prop _⟩ - c h = h.val • P - P := by
  let k (g : G) (h : H) : H := ⟨g⁻¹*h.val*g,hn.conj_mem' _ h.prop _⟩
  let good (g : G) := ∃ P : A, ∀ h : H, g • c (k g h) - c h = h.val • P - P
  have prod (g s : G) (hg : good g) (hs : good s) : good (g*s) := by
    obtain ⟨P,hP⟩ := hg
    obtain ⟨Q,hQ⟩ := hs
    refine ⟨P + g • Q,fun h => ?_⟩
    have eq : k (g*s) h = k s (k g h) := Subtype.ext (by simp [k,mul_assoc])
    have comm : g * (k g h).val = h.val * g := by simp [k,mul_assoc]
    have a := congrArg (g • ·) (hQ (k g h))
    simp only [smul_sub,←mul_smul,comm] at a
    rw [eq,smul_add,←mul_smul]
    have b := hP h
    abel_nf at *
    grind
  have inner (a : H) : good a.val := by
    refine ⟨c a,fun h => ?_⟩
    have eq : a * k a.val h = h * a := Subtype.ext (by simp [k,mul_assoc])
    have b := congrArg c eq
    rw [cross,cross] at b
    abel_nf at *
    grind
  have power (n : ℕ) : good (t^n) := by
    induction n with
    | zero => simpa using inner (1 : H)
    | succ n ih => exact pow_succ t n ▸ prod _ _ ih one
  intro q
  obtain ⟨n,hq⟩ := gen q
  have same : (QuotientGroup.mk (t^n) : G ⧸ H) = QuotientGroup.mk q.out := by
    simpa only [QuotientGroup.mk_pow,Quotient.out_eq] using hq
  let a : H := ⟨(t^n)⁻¹*q.out,QuotientGroup.eq.mp same⟩
  have eq : t^n * a.val = q.out := by simp [a]
  exact eq ▸ prod _ _ (power n) (inner a)

end DyadicDescent
#print axioms DyadicDescent.cyclic_transfer_invariant

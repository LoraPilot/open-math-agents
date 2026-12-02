import CubicUnitSquareclasses
import ConductorSevenOrderSaturation

/-! The three real signs distinguish the eight explicit cubic unit representatives. -/
namespace DyadicDescent
open NumberField
private abbrev Bits := Bool × Bool × Bool
private def representative {G : Type*} [CommGroup G] (s t u : G) (b : Bits) : G :=
  (if b.1 then s else 1)*(if b.2.1 then t else 1)*(if b.2.2 then u else 1)

private noncomputable def negBit (r : ℝ) : Bool := decide (r < 0)

private theorem negBit_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    negBit (a*b) = (negBit a ^^ negBit b) := by
  rcases lt_or_gt_of_ne ha with a1 | a1 <;> rcases lt_or_gt_of_ne hb with b1 | b1 <;>
    simp [negBit,mul_neg_iff,a1,b1,a1.not_gt,b1.not_gt]

theorem seven_unit_class_representatives {L : Type} [Field L] [NumberField L]
    (degree : Module.finrank ℚ L = 3) (B : PowerBasis ℚ L) (T : 𝓞 L)
    (root : (T:L)^3+(T:L)^2-2*(T:L)-1 = 0) (gen : B.gen = (T:L)-2)
    (x : (𝓞 L)ˣ) : ∃ (s i j : Bool) (z : (𝓞 L)ˣ),
      (x : 𝓞 L) = (if s then -1 else 1)*(if i then T else 1)*
        (if j then T+1 else 1)*(z : 𝓞 L)^2 := by
  classical
  have hr : T^3+T^2-2*T-1 = 0 := by apply Subtype.ext; exact root
  have inv₁ : T*(T^2+T-2) = 1 := by linear_combination hr
  have inv₂ : (T+1)*(2-T^2) = 1 := by linear_combination -hr
  let t : (𝓞 L)ˣ := ⟨_,_,inv₁,(mul_comm _ _).trans inv₁⟩
  let u : (𝓞 L)ˣ := ⟨_,_,inv₂,(mul_comm _ _).trans inv₂⟩
  let rep := representative (-1 : (𝓞 L)ˣ) t u
  let S := (powMonoidHom (α := (𝓞 L)ˣ) 2).range
  let q := QuotientGroup.mk' S
  obtain ⟨hfin,bound⟩ := cubic_unit_squareclass_bound L degree
  letI : Finite ((𝓞 L)ˣ ⧸ S) := hfin
  let val (e : L →ₐ[ℚ] ℝ) := e.toRingHom.comp (algebraMap (𝓞 L) L)
  let bit (e : L →ₐ[ℚ] ℝ) (w : (𝓞 L)ˣ) := negBit (val e w)
  have nz (e : L →ₐ[ℚ] ℝ) (w : (𝓞 L)ˣ) : val e w ≠ 0 := (w.isUnit.map (val e)).ne_zero
  have bm (e : L →ₐ[ℚ] ℝ) (a b : (𝓞 L)ˣ) : bit e (a*b) = (bit e a ^^ bit e b) := by
    change negBit (val e ((a:𝓞 L)*b)) = _
    rw [map_mul]; exact negBit_mul (nz e a) (nz e b)
  have formula (e : L →ₐ[ℚ] ℝ) (b : Bits) :
      bit e (rep b) = ((b.1 ^^ (b.2.1 && bit e t)) ^^ (b.2.2 && bit e u)) := by
    obtain ⟨s,i,j⟩ := b
    have one : bit e 1 = false := by simp [bit,negBit]
    have neg : bit e (-1) = true := by simp [bit,negBit]
    cases s <;> cases i <;> cases j <;> simp only [rep,representative,ite_true,ite_false,
      Bool.false_eq_true,reduceCtorEq,bm,one,neg] <;> simp
  obtain ⟨lo,mid,hi,hl,hm,hm0,hh⟩ := seven_real_embeddings B _ root gen
  have signs (e : L →ₐ[ℚ] ℝ) : bit e t = decide (e (T:L)<0) ∧
      bit e u = decide (e (T:L)+1<0) := by
    change _ = _ ∧ decide (e ((T:L)+1)<0) = _
    simp [bit,t,val,negBit]
  have inj : Function.Injective (fun b : Bits => q (rep b)) := by
    intro a b eq
    obtain ⟨w,hw⟩ := QuotientGroup.eq_iff_div_mem.mp eq
    change w^2 = rep a / rep b at hw
    have same (e : L →ₐ[ℚ] ℝ) : bit e (rep a) = bit e (rep b) := by
      rw [← (eq_div_iff_mul_eq'.mp hw),pow_two,bm,bm]
      cases bit e w <;> cases bit e (rep b) <;> rfl
    have H := same hi
    have M := same mid
    have D := same lo
    simp only [formula,(signs hi).1,(signs hi).2,(signs mid).1,(signs mid).2,
      (signs lo).1,(signs lo).2] at H M D
    simp [hh.not_gt,hm0,show ¬ hi (T:L)+1<0 by linarith,
      show ¬ mid (T:L)+1<0 by linarith,show lo (T:L)<0 by linarith,
      show lo (T:L)+1<0 by linarith] at H M D
    exact (by decide : ∀ a b : Bits, a.1 = b.1 →
      (a.1 ^^ a.2.1) = (b.1 ^^ b.2.1) →
      (a.1 != (a.2.1 != a.2.2)) = (b.1 != (b.2.1 != b.2.2)) → a = b) a b H M D
  obtain ⟨b,hb⟩ := (inj.bijective_of_nat_card_le (by simpa [Bits,Nat.card_prod] using bound)).surjective (q x)
  obtain ⟨z,hz⟩ := QuotientGroup.eq_iff_div_mem.mp hb.symm
  change z^2 = x / rep b at hz
  refine ⟨b.1,b.2.1,b.2.2,z,?_⟩
  rw [← (eq_div_iff_mul_eq'.mp hz)]
  obtain ⟨s,i,j⟩ := b
  cases s <;> cases i <;> cases j <;> simp [rep,representative,t,u,mul_comm] <;> ring

end DyadicDescent
#print axioms DyadicDescent.seven_unit_class_representatives

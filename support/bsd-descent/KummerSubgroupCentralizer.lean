import KummerCentralizer

/-! Scalar control on a Kummer subgroup containing a multiple of the full module. -/

namespace DyadicDescent

theorem scalar_on_kummer_subgroup {n : ℕ} (t : ZMod n) (d : ℕ)
    (H : AddSubgroup (ZMod n × ZMod n)) (depth : ∀ P : ZMod n × ZMod n, d • P ∈ H)
    (b : H →+ (ZMod n × ZMod n))
    (upper : ∀ P R : H, R.val=(P.val.1+t*P.val.2,P.val.2) →
      b R=((b P).1+t*(b P).2,(b P).2))
    (lower : ∀ P R : H, R.val=(P.val.1,P.val.2+t*P.val.1) →
      b R=((b P).1,(b P).2+t*(b P).1)) :
    ∃ a : ZMod n, ∀ P : H, t • (d • b P)=(t*a) • P.val := by
  let D := (nsmulAddMonoidHom (α := ZMod n × ZMod n) d).codRestrict H depth
  let f := b.comp D
  obtain ⟨a,ha⟩ := scalar_after_transvections t f (fun x y => upper _ _ (by
    change d • (x+t*y,y) = (d • x+t*(d • y),d • y)
    ext <;> simp [nsmul_eq_mul]; ring)) (fun x y => lower _ _ (by
    change d • (x,y+t*x) = (d • x,d • y+t*(d • x))
    ext <;> simp [nsmul_eq_mul]; ring))
  refine ⟨a,fun P => ?_⟩
  have h : D P.val=d • P := Subtype.ext rfl
  simpa only [f,AddMonoidHom.comp_apply,h,map_nsmul] using ha P.val

/-- In a finite tuple the single scalar becomes one coefficient per rational generator. -/
theorem coefficients_on_kummer_subgroup {n : ℕ} {ι : Type*} [Fintype ι]
    (t : ZMod n) (d : ℕ) (H : AddSubgroup (ι → ZMod n × ZMod n))
    (depth : ∀ P : ι → ZMod n × ZMod n, d • P ∈ H) (b : H →+ (ZMod n × ZMod n))
    (upper : ∀ P R : H, (∀ i, R.val i=((P.val i).1+t*(P.val i).2,(P.val i).2)) →
      b R=((b P).1+t*(b P).2,(b P).2))
    (lower : ∀ P R : H, (∀ i, R.val i=((P.val i).1,(P.val i).2+t*(P.val i).1)) →
      b R=((b P).1,(b P).2+t*(b P).1)) :
    ∃ a : ι → ZMod n, ∀ P : H, t • (d • b P)=∑ i, (t*a i) • P.val i := by
  classical
  let V := ZMod n × ZMod n
  let D := (nsmulAddMonoidHom (α := ι → V) d).codRestrict H depth
  let F := b.comp D
  let axis (i : ι) := AddMonoidHom.single (fun _ : ι => V) i
  have coef (i : ι) : ∃ a : ZMod n, ∀ p : V, t • F (axis i p)=(t*a) • p := by
    apply scalar_after_transvections t (F.comp (axis i))
    · intro x y
      apply upper
      intro j
      change d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x+t*y,y) j = ((d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).1+t*(d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).2,(d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).2)
      by_cases h : j=i
      · subst j; simp [nsmul_eq_mul]; ring
      · simp [Pi.single_eq_of_ne h]; rfl
    · intro x y
      apply lower
      intro j
      change d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y+t*x) j = ((d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).1,(d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).2+t*(d • Pi.single (M := fun _ : ι => ZMod n × ZMod n) i (x,y) j).1)
      by_cases h : j=i
      · subst j; simp [nsmul_eq_mul]; ring
      · simp [Pi.single_eq_of_ne h]; rfl
  choose a ha using coef
  refine ⟨a,fun P => ?_⟩
  have decomp : ∑ i, axis i (P.val i)=P.val := by
    funext j; simp [axis,Finset.sum_apply,Pi.single_apply]
  have eq : D P.val=d • P := Subtype.ext rfl
  calc
    t • (d • b P) = t • F P.val := by rw [show F P.val=b (D P.val) from rfl,eq,map_nsmul]
    _ = ∑ i, t • F (axis i (P.val i)) := by rw [← Finset.smul_sum,← map_sum,decomp]
    _ = _ := Finset.sum_congr rfl fun i _ => ha i (P.val i)

end DyadicDescent
#print axioms DyadicDescent.coefficients_on_kummer_subgroup

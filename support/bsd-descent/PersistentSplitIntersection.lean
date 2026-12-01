import LocallySolubleSplitTwist

/-! A nonzero tower forces an everywhere locally soluble intersection with no global point. -/
namespace DyadicDescent
open WeierstrassCurve ContinuousCohomology NumberField IsDedekindDomain
open scoped Classical

theorem persistent_split_intersection {K : Type} [Field K] [NumberField K]
    (a B : K) (hb : B^2 ≠ 0) (hd : a^2-4*B^2 ≠ 0)
    (S : ℕ → (descentModel a (B^2)).tateShafarevich) (nz : S 0 ≠ 0)
    (kill : descentShaHom a (B^2) hb hd (S 0)=0) (half : ∀ n, 2 • S (n+1)=S n) :
    ∃ r d : K, r ≠ 0 ∧ d ≠ 0 ∧ ¬ SolubleSplitTwist K a B r d ∧
      (∀ p : InfinitePlace K, SolubleSplitTwist p.Completion a B r d) ∧
      (∀ p : HeightOneSpectrum (𝓞 K), SolubleSplitTwist (p.adicCompletion K) a B r d) ∧
      ∃ (t q : AlgebraicClosure K), ∃ hU hT, ∃ (z : cocycles (descentModel (-2*a) (a^2-4*B^2)).galoisRepresentation 1), t^2=algebraMap K (AlgebraicClosure K) r ∧ q^2=algebraMap K _ d ∧
        (∀ n, π _ 1 z=((2^n : ℕ) • descentShaHom a (B^2) hb hd (S (n+1))).val) ∧
        ∀ g : Field.absoluteGaloisGroup K, DescentPrincipal.inhom _ z g =
          (if g.toAlgHom t=t then 0 else Affine.Point.some (algebraMap K _ a+2*algebraMap K _ B) 0 hU)+
          (if g.toAlgHom q=q then 0 else Affine.Point.some 0 0 hT) := by
  obtain ⟨r,d,t,q,nr,nd,tr,qd,inf,fin,⟨hU,hT,z,rep,hz⟩,hP,p,src,hp⟩ :=
    tower_has_locally_soluble_split_twist a B hb hd S kill (half 0)
  refine ⟨r,d,nr,nd,?_,inf,fin,t,q,hU,hT,z,tr,qd,fun n => ?_,hz⟩
  · rintro ⟨u,v,x,y,uv,hx,hy⟩
    have sol := (split_quartic_iff_two_quadrics (V := K) a B r nr).mpr
      ⟨d,u,v,x,y,nd,uv,hx,hy⟩
    obtain ⟨u,v,w,uv,eq⟩ := sol
    have nt : t ≠ 0 := by rintro rfl; exact nr (by simpa using tr.symm)
    apply nz
    apply Subtype.ext
    exact src.symm.trans ((quadratic_class_zero_iff_quartic a (B^2) r hb hd t nt tr p hP hp).mpr
      ⟨u,v,w,uv,by simpa using eq⟩)
  · have down : S 1=(2^n : ℕ) • S (n+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ (2 : ℕ) n,mul_smul,half,←ih]
    rw [rep,←map_nsmul,←down]

end DyadicDescent
#print axioms DyadicDescent.persistent_split_intersection

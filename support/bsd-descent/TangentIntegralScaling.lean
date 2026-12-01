import FiniteTangentTwists

/-! Weighted integral rescaling preserves the twist parameter of the tangent chart. -/

namespace DyadicDescent
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

theorem affine_tangent_rescale {F : Type*} [Field F] (a b r X Y Z c u w s h d : F)
    (pt : AffineTangentChart a b r X Y Z c u w s h) :
    AffineTangentChart (d^2*a) (d^4*b) (d^2*r) (d^4*X) (d^2*Y) (d^3*Z) c
      u (d*w) (d^3*s) (d*h) := by
  obtain ⟨curve,ev,cross,quad⟩ := pt
  unfold conicPolar at ev
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination d^4*curve
  · unfold conicPolar
    linear_combination d^6*ev
  · linear_combination d^4*cross
  · linear_combination d^6*quad

theorem finite_number_field_tangent_twists {K : Type} [Field K] [NumberField K]
    (a b r X Y Z : K) (base : X^2=4*b*Y^2+r*Z^2) (good : 2*b*r*Z ≠ 0) :
    {q : Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range | ∃ c : Kˣ, QuotientGroup.mk c=q ∧
      ∀ p : HeightOneSpectrum (𝓞 K), HasRegularTangentChart (p.adicCompletion K)
        a b r X Y Z (c : K)}.Finite := by
  classical
  let R := 𝓞 K
  obtain ⟨d,den⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ ({a,b,r,X,Y,Z} : Finset K)
  let D : K := algebraMap R K d.val
  have nD : D ≠ 0 := ((IsFractionRing.injective R K).ne_iff.mpr) (nonZeroDivisors.ne_zero d.property)
  have clear (v : K) (hv : v ∈ ({a,b,r,X,Y,Z} : Finset K)) (n : ℕ) :
      ∃ x : R, (x : K)=D^(n+1)*v := by
    obtain ⟨y,hy⟩ := den v hv
    refine ⟨d.val^n*y,?_⟩
    change algebraMap R K (d.val^n*y) = _
    simp only [map_mul,map_pow]
    change (algebraMap R K y) = D*v at hy
    rw [hy,pow_succ]; ring
  obtain ⟨a',ha⟩ := clear a (by simp) 1
  obtain ⟨b',hb⟩ := clear b (by simp) 3
  obtain ⟨r',hr⟩ := clear r (by simp) 1
  obtain ⟨X',hX⟩ := clear X (by simp) 3
  obtain ⟨Y',hY⟩ := clear Y (by simp) 1
  obtain ⟨Z',hZ⟩ := clear Z (by simp) 2
  have eq : X'^2=4*b'*Y'^2+r'*Z'^2 := by
    apply IsFractionRing.injective R K
    push_cast
    change (X' : K)^2=4*(b' : K)*(Y' : K)^2+(r' : K)*(Z' : K)^2
    rw [hX,hb,hY,hr,hZ]; linear_combination D^8*base
  have nonzero : 2*b'*r'*Z' ≠ 0 := by
    intro bad
    have h := congrArg (algebraMap R K) bad
    push_cast at h
    change 2*(b' : K)*(r' : K)*(Z' : K)=0 at h
    rw [hb,hr,hZ] at h
    exact good (by simpa [nD,mul_eq_zero] using h)
  apply (finite_regular_tangent_twists a' b' r' X' Y' Z' eq nonzero).subset
  rintro q ⟨c,hc,loc⟩
  refine ⟨c,hc,fun p => ?_⟩
  obtain ⟨u,w,s,h,ns,pt⟩ := loc p
  let j := algebraMap K (p.adicCompletion K)
  refine ⟨u,j D*w,j D^3*s,j D*h,mul_ne_zero (pow_ne_zero _ ((map_ne_zero j).mpr nD)) ns,?_⟩
  simpa only [ha,hb,hr,hX,hY,hZ,map_mul,map_pow] using
    affine_tangent_rescale _ _ _ _ _ _ _ _ _ _ _ (j D) pt

end DyadicDescent
#print axioms DyadicDescent.finite_number_field_tangent_twists

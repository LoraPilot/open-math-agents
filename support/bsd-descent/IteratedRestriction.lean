import PrincipalCocycle

namespace DescentPrincipal
open CategoryTheory TopRep ContinuousCohomology

/-- A principal witness for the composed action kills the two successive restrictions. -/
theorem iterated_restriction_zero {G H J : Type} [Group G] [Group H] [Group J]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup J]
    (X : TopRep ℤ G) (f : H →ₜ* G) (g : J →ₜ* H) (z : cocycles X 1)
    (P : X) (hP : ∀ s, inhom X z (f (g s)) = X.ρ (f (g s)) P - P) :
    (ContinuousCohomology.map g (𝟙 _) 1).hom
      ((ContinuousCohomology.map f (𝟙 _) 1).hom (π _ 1 z)) = 0 := by
  let Y := res f.toMonoidHom X
  let Z := res g.toMonoidHom Y
  let w : cocycles Y 1 := cocyclesMap f (𝟙 _) 1 z
  let u : cocycles Z 1 := cocyclesMap g (𝟙 _) 1 w
  have hu : π Z 1 u = 0 := π_eq_zero_of_inhom u (P : Z) (fun s =>
    (inhom_cocyclesMap g w s).trans ((inhom_cocyclesMap f z (g s)).trans (hP s)))
  exact (congrArg (fun x => (ContinuousCohomology.map g (𝟙 _) 1).hom x) (map_π f z)).trans
    ((map_π g w).trans hu)

end DescentPrincipal
#print axioms DescentPrincipal.iterated_restriction_zero

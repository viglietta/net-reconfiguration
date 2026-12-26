import Bridge.ChainFaces

namespace Bridge.Chain.Stars
open ConvexUnfolding.RationalArea ConvexUnfolding.SectionC
open SourceReferenceGradients SourceReferenceCurvature SourceCurvatureCycle
open Bridge.ExtraAngle Split Faces Lean.Grind

abbrev Face := Q3 × Q3 × Q3
def grad (f : Face) := graphGradient f.1 f.2.1 f.2.2
def rotate {α : Type} : List α → List α
  | [] => []
  | a::as => as ++ [a]
def turn (a b : Vec) := det2 a b/2
def cycle (gs : List Vec) := ((gs.zip (rotate gs)).map fun t => turn t.1 t.2).sum
def value (ts : List Face) := cycle (ts.map grad)

def plain (a b c : Q3) : List Face :=
  [(a,origin,b),(b,origin,c),(port,b,c),(port,a,b)]
def terminal (a b : Q3) : List Face :=
  [(a,origin,b),(origin,port,b),(port,a,b)]
def upper (a x z y : Q3) : List Face :=
  [(a,origin,x),(x,origin,y),(z,x,y),(port,x,z),(port,a,x)]
def lower (x z y b : Q3) : List Face :=
  [(z,x,y),(origin,z,y),(z,origin,b),(port,z,b),(port,x,z)]
def extraStar (x z y : Q3) : List Face :=
  [(origin,z,y),(z,x,y),(x,origin,y)]

private theorem loop3 (a b c : Face) :
    value [a,b,c] = turn (grad a) (grad b) + turn (grad b) (grad c) +
      turn (grad c) (grad a) := by
  simp only [value,cycle,rotate,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.zip_cons_cons,List.zip_nil_left,List.sum_cons,List.sum_nil]
  grind only

private theorem loop4 (a b c d : Face) :
    value [a,b,c,d] = turn (grad a) (grad b) + turn (grad b) (grad c) +
      turn (grad c) (grad d) + turn (grad d) (grad a) := by
  simp only [value,cycle,rotate,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.zip_cons_cons,List.zip_nil_left,List.sum_cons,List.sum_nil]
  grind only

private theorem loop5 (a b c d e : Face) :
    value [a,b,c,d,e] = turn (grad a) (grad b) + turn (grad b) (grad c) +
      turn (grad c) (grad d) + turn (grad d) (grad e) + turn (grad e) (grad a) := by
  simp only [value,cycle,rotate,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.zip_cons_cons,List.zip_nil_left,List.sum_cons,List.sum_nil]
  grind only

theorem plain_value (a b c : Sample) (cs : List Sample) (ho : YOrder a (b::c::cs)) :
    value (plain (samplePoint a) (samplePoint b) (samplePoint c)) = curvatureAt a b (c::cs) := by
  rw [plain,loop4]
  exact curvatureCycle_eq a b (c::cs) ho

theorem terminal_value (a b : Sample) (ho : YOrder a [b]) :
    value (terminal (samplePoint a) (samplePoint b)) = curvatureAt a b [] := by
  rw [terminal,loop3]
  exact curvatureCycle_eq a b [] ho

private theorem replace (a g b u v : Vec)
    (p : det (sub a g) u = 0) (q : det (sub b g) v = 0) :
    turn a (add g u) + turn (add g u) (add g v) + turn (add g v) b =
      turn a g + turn g b - area g (add g v) (add g u) := by
  simp only [area,sub,det,turn,add,SourceCurvatureCycle.det2] at p q ⊢
  grind only

private theorem split_left (g h : Vec) (b : Sample)
    (hg : g.1/2 + g.2*b.1 + b.2 = 0)
    (hh : h.1/2 + h.2*b.1 + b.2 = 0) (t : Rat) :
    det (sub (leftGradient g) (leftGradient h)) (scale t (2*b.1,-1)) = 0 ∧
    det (sub (leftGradient g) (leftGradient h)) (scale t (-2*b.1,1)) = 0 := by
  simp only [det,sub,leftGradient,scale]
  grind only

theorem upper_value (a x z : Sample) (cs : List Sample) (ρ : Rat)
    (ho : YOrder a (x::z::cs)) (al : alpha x.1 z.1 ≠ 0) (be : beta x.1 z.1 ≠ 0) :
    value (upper (samplePoint a) (samplePoint x) (samplePoint z) (tip x z ρ)) =
      curvatureAt a x (z::cs) - beta x.1 z.1*charge x.1 z.1 ρ := by
  have ax : a.1 ≠ x.1 := by have := ho.1; grind
  have xz : x.1 ≠ z.1 := by have := ho.2.1; grind
  have gap : x.1-z.1 ≠ 0 := by grind
  obtain ⟨ey,_,el⟩ := children x z ρ gap al be
  let A := graphGradient (samplePoint a) origin (samplePoint x)
  let G := graphGradient (samplePoint x) origin (samplePoint z)
  let B := graphGradient port (samplePoint x) (samplePoint z)
  have p : det (sub A G) (zGrad x.1 z.1 ρ) = 0 := by
    unfold A G
    rw [graph_left _ _ ax,graph_left _ _ xz]
    exact (split_left _ _ x (edgeGradient_incidence a x ax).2
      (edgeGradient_incidence x z xz).1 _).1
  have q : det (sub B G) (lGrad x.1 z.1 ρ) = 0 := by
    unfold B G
    rw [graph_right _ _ xz,graph_left _ _ xz]
    simp only [det,sub,rightGradient,leftGradient,lGrad]
    grind only
  have cost := replace _ _ _ _ _ p q
  rw [(loss gap al be G ρ).1] at cost
  rw [← plain_value a x z cs ho,upper,plain,loop4,loop5]
  simp only [grad,ey,el]
  unfold A G B at cost
  grind only

theorem lower_value (x z b : Sample) (cs : List Sample) (ρ : Rat)
    (ho : YOrder x (z::b::cs)) (al : alpha x.1 z.1 ≠ 0) (be : beta x.1 z.1 ≠ 0) :
    value (lower (samplePoint x) (samplePoint z) (tip x z ρ) (samplePoint b)) =
      curvatureAt x z (b::cs) - beta x.1 z.1*charge x.1 z.1 ρ := by
  have zb : z.1 ≠ b.1 := by have := ho.2.1; grind
  have xz : x.1 ≠ z.1 := by have := ho.1; grind
  have gap : x.1-z.1 ≠ 0 := by grind
  obtain ⟨_,ey,el⟩ := children x z ρ gap al be
  let A := graphGradient port (samplePoint x) (samplePoint z)
  let G := graphGradient (samplePoint x) origin (samplePoint z)
  let B := graphGradient (samplePoint z) origin (samplePoint b)
  have p : det (sub A G) (lGrad x.1 z.1 ρ) = 0 := by
    unfold A G
    rw [graph_right _ _ xz,graph_left _ _ xz]
    simp only [det,sub,rightGradient,leftGradient,lGrad]
    grind only
  have q : det (sub B G) (xGrad x.1 z.1 ρ) = 0 := by
    unfold B G
    rw [graph_left _ _ zb,graph_left _ _ xz]
    exact (split_left _ _ z (edgeGradient_incidence z b zb).1
      (edgeGradient_incidence x z xz).2 _).2
  have cost := replace _ _ _ _ _ p q
  rw [(loss gap al be G ρ).2.1] at cost
  rw [← plain_value x z b cs ho,lower,plain,loop4,loop5]
  simp only [grad,ey,el]
  unfold A G B at cost
  grind only

theorem extra_value (x z : Sample) (ρ : Rat) (gap : x.1-z.1 ≠ 0)
    (al : alpha x.1 z.1 ≠ 0) (be : beta x.1 z.1 ≠ 0) :
    value (extraStar (samplePoint x) (samplePoint z) (tip x z ρ)) = charge x.1 z.1 ρ := by
  obtain ⟨ey,ex,el⟩ := children x z ρ gap al be
  let g := graphGradient (samplePoint x) origin (samplePoint z)
  have tri (a b c : Vec) : turn c a + turn a b + turn b c = area a b c := by
    simp only [turn,area,SourceCurvatureCycle.det2,det,sub]
    grind only
  rw [extraStar,loop3]
  simp only [grad,ey,ex,el,tri]
  exact (loss gap al be g ρ).2.2.2

end Bridge.Chain.Stars

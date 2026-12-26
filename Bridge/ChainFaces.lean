import Bridge.ChainPosition
import ConvexUnfolding.Polyhedron.Source.SourceCurvatureCycle

namespace Bridge.Chain.Faces
open ConvexUnfolding.RationalArea ConvexUnfolding.SectionC
open SourceReferenceGradients SourceCurvatureCycle
open Bridge.ExtraAngle Split Lean.Grind

def xy (p : Q3) : Vec := (p.x,p.y)

def orient (a b c : Q3) := det (sub (xy b) (xy a)) (sub (xy c) (xy a))

def tip (x z : Sample) (ρ : Rat) : Q3 :=
  let p := extra x.1 z.1
  ⟨p.1,p.2,beta x.1 z.1*(x.2+z.2)+ρ⟩

theorem incidence (a b c : Q3) (h : orient a b c ≠ 0) :
    let g := graphGradient a b c
    dot g (sub (xy b) (xy a)) = b.z-a.z ∧
    dot g (sub (xy c) (xy a)) = c.z-a.z := by
  simp only [orient,xy,det,sub] at h
  simp only [graphGradient,xy,dot,sub]
  have h₁ := Rat.div_mul_cancel
    (a:=(b.z-a.z)*(c.y-a.y)-(c.z-a.z)*(b.y-a.y)) h
  have h₂ := Rat.div_mul_cancel
    (a:=(b.x-a.x)*(c.z-a.z)-(c.x-a.x)*(b.z-a.z)) h
  constructor <;> grind only

theorem unique (a b c : Q3) (h : orient a b c ≠ 0) (g : Vec) (t : Rat)
    (pa : dot g (xy a) + t = a.z) (pb : dot g (xy b) + t = b.z)
    (pc : dot g (xy c) + t = c.z) :
    graphGradient a b c = g := by
  obtain ⟨ab,ac⟩ := incidence a b c h
  simp only [orient,xy,det,sub,dot] at h pa pb pc ab ac
  apply Prod.ext <;> grind only

theorem areas (x z : Sample) (ρ : Rat) :
    let X := samplePoint x
    let Z := samplePoint z
    let Y := tip x z ρ
    orient X origin Y = (x.1-z.1)*beta x.1 z.1/2 ∧
    orient origin Z Y = (x.1-z.1)*beta x.1 z.1/2 ∧
    orient Z X Y = (x.1-z.1)*alpha x.1 z.1/2 := by
  have eq : alpha x.1 z.1 + 2*beta x.1 z.1 = 1 := by unfold beta; grind
  simp only [orient,det,sub,xy,origin,tip,samplePoint,extra,ExtraAngle.column,L,add,scale]
  grind only

theorem children (x z : Sample) (ρ : Rat)
    (gap : x.1-z.1 ≠ 0) (al : alpha x.1 z.1 ≠ 0) (be : beta x.1 z.1 ≠ 0) :
    let X := samplePoint x
    let Z := samplePoint z
    let Y := tip x z ρ
    let g := graphGradient X origin Z
    graphGradient X origin Y = add g (zGrad x.1 z.1 ρ) ∧
    graphGradient origin Z Y = add g (xGrad x.1 z.1 ρ) ∧
    graphGradient Z X Y = add g (lGrad x.1 z.1 ρ) := by
  intro X Z Y g
  have diff : x.1 ≠ z.1 := by grind
  obtain ⟨u,v⟩ := edgeGradient_incidence x z diff
  have gx : dot g (ExtraAngle.column x.1) = x.2 := by
    unfold g X Z
    rw [graph_left x z diff]
    unfold dot leftGradient ExtraAngle.column
    grind only
  have gz : dot g (ExtraAngle.column z.1) = z.2 := by
    unfold g X Z
    rw [graph_left x z diff]
    unfold dot leftGradient ExtraAngle.column
    grind only
  have gy : dot g (extra x.1 z.1) + ρ = Y.z := by
    simp only [Y,tip,extra,L,ExtraAngle.column,scale,add,dot] at gx gz ⊢
    grind only
  have go : dot g L = 0 := by simp [L,dot]; grind
  obtain ⟨lx,lz,xo,xz,zo,zx,ly,xy',zy⟩ := planes (ρ:=ρ) gap al be
  obtain ⟨e,f,j⟩ := areas x z ρ
  have e' : orient X origin Y ≠ 0 := by rw [e]; grind only
  have f' : orient origin Z Y ≠ 0 := by rw [f]; grind only
  have j' : orient Z X Y ≠ 0 := by rw [j]; grind only
  have px : xy X = ExtraAngle.column x.1 := rfl
  have pz : xy Z = ExtraAngle.column z.1 := rfl
  have py : xy Y = extra x.1 z.1 := rfl
  have po : xy origin = L := rfl
  have add_dot (a b p : Vec) : dot (add a b) p = dot a p + dot b p := by
    simp only [dot,add]; grind only
  have hx : X.z = x.2 := rfl
  have hz : Z.z = z.2 := rfl
  have ho : origin.z = 0 := rfl
  simp only [xTerm,zTerm,lTerm] at lx lz xo xz zo zx ly xy' zy
  refine ⟨unique _ _ _ e' _ 0 ?_ ?_ ?_, unique _ _ _ f' _ 0 ?_ ?_ ?_,
    unique _ _ _ j' _ (ρ/alpha x.1 z.1) ?_ ?_ ?_⟩ <;>
    simp only [px,pz,py,po,hx,hz,ho,add_dot] <;> grind only

end Bridge.Chain.Faces

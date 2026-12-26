import Bridge.ChainPatch

namespace Bridge.Chain.Patch
open SingleCut Plan Padded ConvexUnfolding.SectionC
open SourceReferenceGradients DyadicBounds
open SourceCurvatureCycle (origin port)
open Lean.Grind
noncomputable section

def ccw (f : Stars.Face) := 0 < Faces.orient f.1 f.2.1 f.2.2
def positive (ts : List Stars.Face) := ∀ f ∈ ts, ccw f

private theorem pair (a b : Sample) (higher : b.1 < a.1) :
    ccw (samplePoint a,origin,samplePoint b) ∧
    ccw (port,samplePoint a,samplePoint b) := by
  simp only [ccw,Faces.orient,Faces.xy,ExtraAngle.det,ExtraAngle.sub,samplePoint,origin,port]
  grind only

private theorem plain (a b : Sample) (cs : List Sample) (ord : YOrder a (b::cs)) :
    positive (regular (a::b::cs)) := by
  obtain ⟨u,v⟩ := pair a b ord.1
  cases cs with
  | nil =>
    have base : ccw (origin,port,samplePoint b) := by
      have hb : 0 < b.1 := ord.2
      simp only [ccw,Faces.orient,Faces.xy,ExtraAngle.det,ExtraAngle.sub,samplePoint,origin,port]
      grind only
    simp [positive,regular,Stars.terminal,u,v,base]
  | cons c cs =>
    obtain ⟨s,t⟩ := pair b c ord.2.1
    simp [positive,regular,Stars.plain,u,v,s,t]

variable {ι : Type} (d : Problem ι) {p q L : Nat}

private theorem split (fine : Precision d p q L) (l : ι × Bool) :
    positive (star d p q (.P l)) ∧ positive (star d p q (.Q l)) ∧
    positive (star d p q (.Y l)) := by
  obtain ⟨a,x,z,b,cs,e,f,hx,hz,ord,_⟩ := group d fine l
  have gap : x.1-z.1 = radius p := by rw [hx,hz,split_gap]
  have sm : radius p ≤ 1/4 := Rat.le_trans (radius_mono 2 p
    (by have := fine.fine; omega)) (by decide +kernel)
  have rp := radius_pos p
  have pos : 0 < x.1-z.1 := by grind only
  obtain ⟨al,be,_⟩ := Split.denominator pos (by grind only)
  have left := Rat.mul_pos pos al
  have other := Rat.mul_pos pos (show 0 < ExtraAngle.beta x.1 z.1 by grind only)
  let X := samplePoint x
  let Z := samplePoint z
  let Y := Faces.tip x z (rise d p q l)
  obtain ⟨m,n,o⟩ := Faces.areas x z (rise d p q l)
  have a1 : ccw (X,origin,Y) := by change 0 < Faces.orient X origin Y; rw [m]; grind only
  have a2 : ccw (origin,Z,Y) := by change 0 < Faces.orient origin Z Y; rw [n]; grind only
  have a3 : ccw (Z,X,Y) := by change 0 < Faces.orient Z X Y; rw [o]; grind only
  obtain ⟨u,v⟩ := pair a x ord.1
  have w := (pair x z ord.2.1).2
  obtain ⟨s,t⟩ := pair z b ord.2.2.1
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  unfold X Z Y at *
  simp [positive,star,e,f,point,sx,sz,Stars.upper,Stars.lower,Stars.extraStar,u,v,w,s,t,a1,a2,a3]

theorem positive_star (fine : Precision d p q L) (v : Point d) (mem : v ∈ Sequence.order d) :
    positive (star d p q v) := by
  have base (yes : onColumn d v) : positive (regular (window d p q v)) := by
    obtain ⟨a,b,cs,e,_,ord,_⟩ := read d fine v (List.mem_filter.mpr ⟨mem,yes⟩)
    rw [e]
    exact plain a b cs ord
  cases v with
  | P l => exact (split d fine l).1
  | Q l => exact (split d fine l).2.1
  | Y l => exact (split d fine l).2.2
  | _ => exact base rfl

end
end Bridge.Chain.Patch

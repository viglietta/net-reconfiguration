import HullSpec
import FlatAtlas
import RouteParent
import ConvexUnfolding.Nets.Strong.GluedPart

namespace NetSpace.Triangle.Input
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut}

structure Model (x : Input) (d : Solid x.n) (a : x.Cut) : Prop where
  surface : Surface x.form d
  closed : ∀ f p, d.onFace f p ↔ x.closedTriangle f p
  opened : ∀ f p, d.inside f p ↔ x.openTriangle f p
  links : ∀ f g : x.Face, Adjacent x.mesh (Bridge.hinges a) f.val g.val ↔
    ∃ j, (d.tree.parent j = f ∧ j.succ = g) ∨ (d.tree.parent j = g ∧ j.succ = f)

def fid (x : Input) (i : Nat) : x.Face :=
  if h : i < x.n + 1 then ⟨i,h⟩ else 0

@[simp] theorem fid_val (x : Input) (f : x.Face) : x.fid f.val = f := by
  simp [fid,f.isLt]

theorem index_eq (x : Input) {i : Nat} (hi : i < x.mesh.faces.length) :
    (x.fid i).val = i := by
  rw [← x.face_count] at hi
  simp [fid,hi]

theorem face_lt (x : Input) (i : x.Face) : i.val < x.mesh.faces.length := by
  rw [← x.face_count]; exact i.isLt

def vertex (x : Input) (f : x.Face) (k : Fin 3) := vec (spatialCorner (x.triangle f) k)

def planar (x : Input) (d : Solid x.n) (f : x.Face) : TriangleSemantics.Triangle ℝ :=
  ⟨plot d f (x.vertex f 0),plot d f (x.vertex f 1),plot d f (x.vertex f 2)⟩

def drawing (x : Input) (d : Solid x.n) (i : Nat) := x.planar d (x.fid i)

@[simp] theorem drawing_val (x : Input) (d : Solid x.n) (f : x.Face) :
    x.drawing d f.val = x.planar d f := by simp [drawing]

theorem plane_corner (x : Input) (d : Solid x.n) (f : x.Face) (k : Fin 3) :
    corner (x.planar d f) k = plot d f (x.vertex f k) := by
  fin_cases k <;> rfl

theorem plane_comb (x : Input) (d : Solid x.n) (f : x.Face) (α β γ : ℝ) (s : α+β+γ=1) :
    combination (x.planar d f) α β γ = plot d f (x.bary f α β γ) := by
  change _ = plot d f (mix α β γ (x.vertex f 0) (x.vertex f 1) (x.vertex f 2))
  simp only [combination,planar,plot,place_mix _ _ _ _ _ _ s]
  simp only [rot,mix,turn_plus,turn_smul]
  rfl

theorem real_sq (v w : RationalArea.Q3) :
    embed (K:=ℝ) (RationalArea.sq3 (RationalArea.sub3 v w)) = Spatial.sq (vec v - vec w) := by
  have cast (q : Rat) : embed (K:=ℝ) q = (q:ℝ) := by rw [Rat.cast_def]
  simp [cast,vec,point,Target.real,RationalArea.sq3,RationalArea.dot3,RationalArea.sub3,Spatial.sq,dot]

namespace Model
variable (h : Model x d a)
include h

theorem corner_mem (f : x.Face) (k : Fin 3) : d.onFace f (x.vertex f k) := by
  rw [h.closed]
  have w : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases w with rfl|rfl|rfl
  · exact ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp [bary];rfl⟩
  · exact ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp [bary];rfl⟩
  · exact ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp [bary];rfl⟩

theorem metric (f : x.Face) (k l : Fin 3) :
    PlaneRigidity.sq (PlaneRigidity.sub (plot d f (x.vertex f k)) (plot d f (x.vertex f l))) =
      embed (RationalArea.sq3 (RationalArea.sub3 (spatialCorner (x.triangle f) k)
        (spatialCorner (x.triangle f) l))) := by
  rw [real_sq]
  simpa only [vertex,pow_two,PlaneRigidity.sq,PlaneRigidity.dot,PlaneRigidity.sub] using
    plot_metric d (h.corner_mem f k) (h.corner_mem f l)

theorem develops (f : x.Face) : Develops (x.planar d f) (x.triangle f) := by
  refine ⟨h.metric f 1 0,h.metric f 2 0,?_⟩
  have e (s : SpatialTriangle) :
      RationalArea.sub3 (sideU s) (sideV s) = RationalArea.sub3 s.b s.c := by
    simp [sideU,sideV,RationalArea.sub3]
  rw [e]
  exact h.metric f 1 2

theorem metrics (i : Nat) (hi : i < x.mesh.faces.length) :
    Develops (x.drawing d i) (faceAt x.mesh i).triangle := by
  have t := h.develops (x.fid i)
  unfold triangle at t
  rw [x.index_eq hi] at t
  exact t

theorem image (f : x.Face) (p : ℝ × ℝ) :
    Interior (x.planar d f) p ↔ ∃ u, d.inside f u ∧ p = plot d f u := by
  constructor
  · rintro ⟨b,c,e,bp,cp,ep,s,rfl⟩
    exact ⟨_, (h.opened _ _).mpr ⟨b,c,e,bp,cp,ep,s,rfl⟩,x.plane_comb d f _ _ _ s⟩
  · rintro ⟨u,mem,rfl⟩
    obtain ⟨b,c,e,bp,cp,ep,s,rfl⟩ := (h.opened _ _).mp mem
    exact ⟨b,c,e,bp,cp,ep,s,(x.plane_comb d f _ _ _ s).symm⟩

theorem boundary (f : x.Face) (p : ℝ × ℝ) :
    Closed (x.planar d f) p ↔ ∃ u, d.onFace f u ∧ p = plot d f u := by
  constructor
  · rintro ⟨b,c,e,bp,cp,ep,s,rfl⟩
    exact ⟨_, (h.closed _ _).mpr ⟨b,c,e,bp,cp,ep,s,rfl⟩,x.plane_comb d f _ _ _ s⟩
  · rintro ⟨u,mem,rfl⟩
    obtain ⟨b,c,e,bp,cp,ep,s,rfl⟩ := (h.closed _ _).mp mem
    exact ⟨b,c,e,bp,cp,ep,s,(x.plane_comb d f _ _ _ s).symm⟩

end Model
end
end NetSpace.Triangle.Input

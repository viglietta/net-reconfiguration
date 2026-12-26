import HullBasis

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

variable {x} {d : Solid x.n} {f : x.Face} {p : V}

def Reads (x : Input) (d : Solid x.n) (f : x.Face) (T : ℝ → ℝ → ℝ → ℝ) :=
  ∃ g, g ≠ f ∧ ∃ k : ℝ, 0 < k ∧ ∀ a b c : ℝ, a+b+c = 1 →
    gap (d.plane g) (d.offset g) (x.bary f a b c) = T a b c * k

namespace Reads
variable {T : ℝ → ℝ → ℝ → ℝ} (t : x.Reads d f T) {a b c : ℝ}
include t

theorem nonneg (s : a+b+c=1) (h : d.contains (x.bary f a b c)) : 0 ≤ T a b c := by
  obtain ⟨g,_,k,pos,l⟩ := t
  have e : 0 ≤ gap (d.plane g) (d.offset g) (x.bary f a b c) := sub_nonneg.mpr (h g)
  rw [l a b c s] at e
  exact nonneg_of_mul_nonneg_left e pos

theorem positive (s : a+b+c=1) (h : d.inside f (x.bary f a b c)) : 0 < T a b c := by
  obtain ⟨g,ne,k,pos,l⟩ := t
  have e : 0 < gap (d.plane g) (d.offset g) (x.bary f a b c) := sub_pos.mpr (h.2 g ne)
  rw [l a b c s] at e
  exact pos_of_mul_pos_left e pos.le

theorem zero (s : a+b+c=1) {u v w : ℝ} (r : u+v+w=1)
    (e : ∀ g, d.onFace g (x.bary f a b c) → d.onFace g (x.bary f u v w))
    (h : d.contains (x.bary f a b c)) (z : T a b c = 0) : T u v w = 0 := by
  obtain ⟨g,_,k,pos,l⟩ := t
  have h0 : gap (d.plane g) (d.offset g) (x.bary f a b c) = 0 := by
    rw [l a b c s,z,zero_mul]
  have t0 := (e g ⟨h,(sub_eq_zero.mp h0).symm⟩).2
  have h1 : gap (d.plane g) (d.offset g) (x.bary f u v w) = 0 := sub_eq_zero.mpr t0.symm
  rw [l u v w r,mul_eq_zero] at h1
  exact h1.resolve_right pos.ne'

end Reads

namespace Forms
variable (h : x.Forms d.plane d.offset)
include h

theorem readA (f : x.Face) : x.Reads d f (fun a _ _ => a) := by
  obtain ⟨g,ne,i,j,k⟩ := x.oppositeA f
  refine ⟨g,ne,_,h.positive (x.qa f) i,?_⟩
  intro a b c s
  rw [x.bary_gap f _ _ s,h.zero j,h.zero k]
  ring

theorem readB (f : x.Face) : x.Reads d f (fun _ b _ => b) := by
  obtain ⟨g,ne,i,j,k⟩ := x.oppositeB f
  refine ⟨g,ne,_,h.positive (x.qb f) j,?_⟩
  intro a b c s
  rw [x.bary_gap f _ _ s,h.zero i,h.zero k]
  ring

theorem readC (f : x.Face) : x.Reads d f (fun _ _ c => c) := by
  obtain ⟨g,ne,i,j,k⟩ := x.oppositeC f
  refine ⟨g,ne,_,h.positive (x.qc f) k,?_⟩
  intro a b c s
  rw [x.bary_gap f _ _ s,h.zero i,h.zero j]
  ring

theorem closed (f : x.Face) (p : V) : d.onFace f p ↔ x.closedTriangle f p := by
  constructor
  · rintro ⟨inD,on⟩
    obtain ⟨a,b,c,s,rfl⟩ := x.on_coordinates h on
    exact ⟨a,b,c,(h.readA f).nonneg s inD,(h.readB f).nonneg s inD,
      (h.readC f).nonneg s inD,s,rfl⟩
  · intro u
    refine ⟨h.contains u,?_⟩
    obtain ⟨a,b,c,_,_,_,s,rfl⟩ := u
    exact h.on_plane f s

theorem interior (f : x.Face) (p : V) : d.inside f p ↔ x.openTriangle f p := by
  constructor
  · intro inside
    obtain ⟨a,b,c,s,e⟩ := x.on_coordinates h inside.1.2
    subst p
    exact ⟨a,b,c,(h.readA f).positive s inside,(h.readB f).positive s inside,
      (h.readC f).positive s inside,s,rfl⟩
  · intro u
    refine ⟨(h.closed f p).mpr ?_,h.inside u⟩
    obtain ⟨a,b,c,pa,pb,pc,s,e⟩ := u
    exact ⟨a,b,c,pa.le,pb.le,pc.le,s,e⟩

theorem facets (f : x.Face) : ∃ p, d.inside f p :=
  ⟨_,(h.interior f _).mpr ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩⟩

end Forms

theorem onFace_iff (x : Input) {d : Solid x.n} (s : Surface x.form d) (f : x.Face) (p : V) :
    d.onFace f p ↔ x.closedTriangle f p := Forms.closed (x:=x) (d:=d) s.forms f p

theorem inside_iff (x : Input) {d : Solid x.n} (s : Surface x.form d) (f : x.Face) (p : V) :
    d.inside f p ↔ x.openTriangle f p := Forms.interior (x:=x) (d:=d) s.forms f p

end
end NetSpace.Triangle.Input

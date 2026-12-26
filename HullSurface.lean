import HullIncidence

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

variable {x} {d : Solid x.n}
namespace Forms
variable (h : x.Forms d.plane d.offset)
include h

theorem hinged (a : x.Aligned d) (i : Fin x.n) :
    ∃ y, y ≠ d.pin i ∧ ∀ p, p = d.pin i ∨ p = y →
      d.onFace i.succ p ∧ d.onFace (d.tree.parent i) p := by
  obtain ⟨e,j,pin⟩ := a i
  rw [pin,x.pin_eq]
  refine ⟨x.vtx (x.label e).2,(x.different e).symm,?_⟩
  intro p hp
  have both (f) (t : f = x.form.left e ∨ f = x.form.right e) :
      d.onFace f p := by
    have k := (x.incident_iff _ e).mp t
    rcases hp with rfl|rfl
    · exact h.at_corner k.1
    · exact h.at_corner k.2
  rcases j with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨both _ (.inr r.symm),both _ (.inl l.symm)⟩
  · exact ⟨both _ (.inl l.symm),both _ (.inr r.symm)⟩

theorem solid (a : x.Aligned d) : d.Input := by
  refine ⟨h.volume,x.bounded h,h.facets,⟨_,h.listed,?_⟩,h.hinged a⟩
  intro p hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨v.1,v.2.1,v.2.2,rfl⟩

end Forms

theorem surface (x : Input) (d : Solid x.n) (h : x.Forms d.plane d.offset)
    (a : x.Aligned d) : Surface x.form d := by
  refine ⟨h.solid a,h,h.listed,x.vertices_nodup,x.index,?_,?_,x.lr_ne,h.corners,h.complete⟩
  · intro i
    rw [x.vertex_eq,x.vertex_eq]
    exact x.different i
  · intro i
    rw [x.pin_eq,x.vertex_eq]
    rfl

end
end NetSpace.Triangle.Input

import FlatFaces

namespace NetSpace.Triangle.Input
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut}

namespace Model
variable (h : Model x d a)
include h

theorem third {f g : x.Face} (ne : f ≠ g) {k l : Fin 3} (kl : k ≠ l)
    (u : d.onFace g (x.vertex f k)) (v : d.onFace g (x.vertex f l))
    (m : Fin 3) (w : d.onFace g (x.vertex f m)) : m=k ∨ m=l := by
  by_contra miss
  have all (i : Fin 3) : dot (d.plane g) (x.vertex f i) = d.offset g := by
    have e : i=k ∨ i=l ∨ i=m := by omega
    rcases e with rfl|rfl|rfl
    · exact u.2
    · exact v.2
    · exact w.2
  obtain ⟨p,q⟩ := h.surface.solid.facets f
  have off := q.2 g ne.symm
  obtain ⟨b,c,e,_,_,_,s,rfl⟩ := (h.closed f p).mp q.1
  change dot (d.plane g) (mix b c e (x.vertex f 0) (x.vertex f 1) (x.vertex f 2)) < _ at off
  simp only [mix,dot_plus,dot_right,all] at off
  nlinarith [congrArg (fun u => u * d.offset g) s]

def AtEdge (x : Input) (a : x.Cut) (f g : x.Face) (k l : Fin 3) :=
  x.vertex f k = x.vertex g l ∧ MeshIdentified x.mesh (Bridge.hinges a) (f.val,k.val) (g.val,l.val)

omit h in
theorem AtEdge.flip {f g : x.Face} {k l : Fin 3} (t : AtEdge x a f g k l) :
    AtEdge x a g f l k := ⟨t.1.symm,t.2.symm⟩

theorem follow_aux {f g : x.Face} (ne : f ≠ g) {k l i j : Fin 3} (kl : k ≠ l)
    (u : AtEdge x a f g k i) (v : AtEdge x a f g l j)
    (m : Fin 3) (w : d.onFace g (x.vertex f m)) : ∃ t, AtEdge x a f g m t := by
  have left : d.onFace g (x.vertex f k) := u.1.symm ▸ h.corner_mem g i
  have right : d.onFace g (x.vertex f l) := v.1.symm ▸ h.corner_mem g j
  rcases h.third ne kl left right m w with rfl|rfl
  · exact ⟨i,u⟩
  · exact ⟨j,v⟩

theorem follow {f g : x.Face} (adj : Adjacent x.mesh (Bridge.hinges a) f.val g.val)
    (m : Fin 3) (w : d.onFace g (x.vertex f m)) : ∃ t, AtEdge x a f g m t := by
  obtain ⟨i,hi,kept,faces⟩ := adj
  have ev := (BinaryTarget.meshFromData_valid _ _ x.good).2.2 i hi
  let e := edgeAt x.mesh i
  have ne : x.fid e.face0 ≠ x.fid e.face1 := by
    intro z
    have k := congrArg Fin.val z
    rw [x.index_eq ev.1,x.index_eq ev.2.1] at k
    exact ev.2.2.1 k
  have l : AtEdge x a (x.fid e.face0) (x.fid e.face1) e.left0 e.left1 := by
    unfold AtEdge vertex triangle
    rw [x.index_eq ev.1,x.index_eq ev.2.1]
    exact ⟨congrArg vec ev.2.2.2.2.2.1,.left i hi kept⟩
  have r : AtEdge x a (x.fid e.face0) (x.fid e.face1) e.right0 e.right1 := by
    unfold AtEdge vertex triangle
    rw [x.index_eq ev.1,x.index_eq ev.2.1]
    exact ⟨congrArg vec ev.2.2.2.2.2.2,.right i hi kept⟩
  rcases faces with ⟨f0,f1⟩|⟨f1,f0⟩
  · have u : x.fid e.face0 = f := by rw [show e.face0=f.val from f0,x.fid_val]
    have v : x.fid e.face1 = g := by rw [show e.face1=g.val from f1,x.fid_val]
    rw [u,v] at l r ne
    exact h.follow_aux ne ev.2.2.2.1 l r m w
  · have u : x.fid e.face0 = g := by rw [show e.face0=g.val from f0,x.fid_val]
    have v : x.fid e.face1 = f := by rw [show e.face1=f.val from f1,x.fid_val]
    rw [u,v] at l r ne
    exact h.follow_aux ne.symm ev.2.2.2.2.1 l.flip r.flip m w

end Model
end
end NetSpace.Triangle.Input
